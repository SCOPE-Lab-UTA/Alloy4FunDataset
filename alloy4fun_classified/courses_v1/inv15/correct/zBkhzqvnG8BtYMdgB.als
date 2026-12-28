open util/ordering[Grade]

sig Person {
	teaches : set Course,
	enrolled : set Course,
	projects : set Project
}

sig Professor,Student in Person {}



sig Course {
	projects : set Project,
	grades : Person -> Grade
}


sig Project {}

sig Grade {}

// Specify the following properties
// You can check their correctness with the different commands and
// when specifying each property you can assume all the previous ones to be true

pred inv1 {
	// Only students can be enrolled in courses
	all p : Person - Student | p.enrolled = none
}


pred inv2 {
	// Only professors can teach courses
  	all p : Person - Professor | p.teaches = none

}


pred inv3 {
	// Courses must have teachers
  	all c : Course | c in Professor.teaches

}


pred inv4 {
	// Projects are proposed by one course
  	all p : Project | p in Course.projects
	all c1,c2 : Course | all p: Project | (p in c1.projects and p in c2.projects) implies c1 = c2
}


pred inv5 {
	// Only students work on projects and 
	// projects must have someone working on them
  	all p : Person - Student | p.projects = none
  	all p : Project | p in Student.projects

}


pred inv6 {
	// Students only work on projects of courses they are enrolled in
	all s : Student | all p : Project | p in s.projects implies p in s.enrolled.projects
}


pred inv7 {
	// Students work on at most one project per course
	all s : Student | all p1,p2 : Project | all c : Course| (p1+p2) in s.projects and (p1+p2) in c.projects implies p1 = p2
}



pred inv8 {
	// A professor cannot teach herself
  	all p : Professor | all c : Course | c in p.teaches implies c not in p.enrolled

}


pred inv9 {
	// A professor cannot teach colleagues

	
  	
  
    all p1,p2 : Professor | all c1:Course | (p1!=p2 and p1->c1 in teaches and p2->c1 in teaches) implies (all c2 : Course | c2 in p1.teaches implies c2 not in p2.enrolled)
}


pred inv10 {
	// Only students have grades
  	all c : Course | all p : Person | p in c.grades.Grade implies p in Student

}


pred inv11 {
	// Students only have grades in courses they are enrolled
	all c : Course | all s : Student | s in c.grades.Grade implies c in s.enrolled
}


pred inv12 {
	// Students have at most one grade per course
	all s: Student | all g1,g2 : Grade | all c : Course | s->g1 in c.grades and s->g2 in c.grades implies g1 = g2

}


pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course
  	all s : Student | all c : Course |
  	s in c.grades.last implies (some p : Project | p in c.projects and p in s.projects)
}


pred inv14 {
	// A student cannot work with the same student in different projects
  	all s1,s2 : Student | all p1,p2 : Project |
  	(s1->p1 in projects and s2->p1 in projects and s1!=s2 and p1!=p2) implies
  	( (s1->p2 not in projects) or (s2->p2 not in projects) )

}


pred inv15 {
	// Students working on the same project in a course cannot have marks differing by more than one unit
	all p : Project | all s1,s2 : Student | all c : Course |
  	(s1!=s2 and p in s1.projects and p in s2.projects and p in c.projects) implies
  	(all g1,g2 : Grade | g1 in s1.(c.grades) and g2 in s2.(c.grades) 
  	implies (g1=prev[g2] or g2=prev[g1] or g1=g2))
	
}

//SECRET
pred inv1o {
	enrolled in Student -> Course
}

//SECRET
pred inv2o {
	teaches in Professor -> Course
}

//SECRET
pred inv3o {
	teaches in Person some -> Course
}

//SECRET
pred inv4o {
	all p : Project | one (Course <: projects).p
}

//SECRET
pred inv5o {
	all p : Project | some (Person <: projects).p
	all p : Project | (Person <: projects).p in Student
}

//SECRET
pred inv6o {
	all p : Person | p.projects in p.enrolled.projects
}

//SECRET
pred inv7o {
	all p : Person, c : Course | lone p.projects & c.projects
}

//SECRET
pred inv8o {
	(all p : Person | no p.teaches & p.enrolled)
}

//SECRET
pred inv9o {
	all p : Person | no (p.teaches.~teaches - p) & p.teaches.~enrolled
}

//SECRET
pred inv10o {
	Course.grades.Grade in Student
}

//SECRET
pred inv11o {
	all c : Course | c.grades.Grade in enrolled.c
}

//SECRET
pred inv12o {
	all p : Person, c : Course | lone p.(c.grades)
}

//SECRET
pred inv13o {
	all c : Course, p : Person | last in p.(c.grades) implies some p.projects & c.projects
}

//SECRET
pred inv14o {
	all p : Person, disj x,y : p.projects | no ((Person <: projects).x & projects.y) - p
}

//SECRET
pred inv15o {
	all c : Course, p : c.projects, disj x,y : (Person <: projects).p | some c.grades[x] and some c.grades[y] implies c.grades[x] in c.grades[y].(prev+iden+next)
}

// --- Output Directed Debugging (ODD) Comparisons ---
pred ODD_student { inv15 }
pred ODD_oracle { inv15o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o and inv10o and inv11o and inv12o and inv13o and inv14o }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
