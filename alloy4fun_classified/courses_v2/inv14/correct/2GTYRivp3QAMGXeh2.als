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

pred inv14 {
  all x,y:Student | lone z:Project | z in x.projects and z in y.projects and x!=y
	// A student cannot work with the same student in different projects

}
pred inv12 {
 all x:Student | all y:Course | lone z:Grade | x->z in y.grades
  
	// Students have at most one grade per course

}
pred inv11 {
	// Students only have grades in courses they are enrolled
	all x:Student | all y:Course | all g:Grade| y not in x.enrolled implies x->g not in y.grades
}


pred inv10 {
  	all x:Person | all z:Course | all y:Grade | x->y in z.grades implies x in Student
	// Only students have grades
}
pred inv9 {
  	 all x,y:Person| all z,w:Course | (z in x.teaches and z in y.teaches and x in Professor and w in x.teaches) implies w not in y.enrolled
	// A professor cannot teach colleagues

}

pred inv8 {
  all x:Professor| all y:Course | y in x.enrolled implies y not in x.teaches
	// A professor cannot teach herself

}

pred inv7 {
	// Students work on at most one project per course
	all x:Student | all y,g:Course | all z,w:Project | (z in x.projects and w in x.projects and 
  z in y.projects and w in g.projects and z!=w) implies y!=g 
}


pred inv6 {
	// Students only work on projects of courses they are enrolled in
	all x:Student | all y:Project | all z:Course| (y in x.projects and y in z.projects)implies z in x.enrolled
}
pred inv5 {
	// Only students work on projects and 
	// projects must have someone working on them
	all x:Person | x not in Student implies #(x.projects)=0
  	all x:Project | some y:Person | x in y.projects
}
pred inv4 { 
 
  all x: Project |one c : Course | x in c.projects
	// Projects are proposed by one course

}
pred inv1 {
  all x : Person | x not in Student implies #(x.enrolled)=0
	// Only students can be enrolled in courses

}


pred inv2 {
  all x : Person | x not in Professor implies #(x.teaches)=0
	// Only professors can teach courses
}
pred inv3 {
  	all x : Course | #(teaches.x)>0
	// Courses must have teachers
}

















pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course

}





pred inv15 {
	// Students working on the same project in a course cannot have marks differing by more than one unit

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
pred ODD_student { inv14 }
pred ODD_oracle { inv14o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o and inv10o and inv11o and inv12o and inv13o }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
