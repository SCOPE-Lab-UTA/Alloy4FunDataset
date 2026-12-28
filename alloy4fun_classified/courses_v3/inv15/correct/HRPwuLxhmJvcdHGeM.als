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
// Specify the following properties.
// You can check their correctness with the different commands and
// when specifying each property you can assume all the previous ones to be true.

pred inv1 {
	// Only students can be enrolled in courses
  
  	
  	all x : Person - Student | no x.enrolled
	
}


pred inv2 {
	// Only professors can teach courses
  
    
  	all x : Person - Professor | no x.teaches

}


pred inv3 {
	// Courses must have teachers
  
  	all c : Course | (some p : Professor | c in p.teaches)

}


pred inv4 {
	// Projects are proposed by one course
  
  	all p : Project | (one c : Course | p in c.projects)

}


pred inv5 {
	// Only students work on projects and 
	// projects must have someone working on them
  
  	all person : Person - Student | no person.projects
  	all p : Project | (some s : Student | p in s.projects)

}


pred inv6 {
	// Students only work on projects of courses they are enrolled in
  
  	all u : Student | (all p: u.projects | (some c : Course | c in u.enrolled and p in c.projects ) )

}


pred inv7 {
	// Students work on at most one project per course
  
  	all u : Student | (all c : u.enrolled | lone (c.projects & u.projects))

}


pred inv8 {
	// A professor cannot teach herself
  
  	
  	all x : Professor | no (x.teaches & x.enrolled)

}


pred inv9 {
	// A professor cannot teach colleagues
  	
  	all p : Professor | (all col : Professor - p | some (col.teaches & p.teaches) implies no (col.enrolled & p.teaches))

}


pred inv10 {
	// Only students have grades
  	all c : Course | (all p : Person, g : Grade | p->g in c.grades implies p in Student)

}


pred inv11 {
	// Students only have grades in courses they are enrolled
  
  	all c : Course | (all s : Student, g : Grade | s->g in c.grades implies c in s.enrolled )

}


pred inv12 {
	// Students have at most one grade per course
  
  	all c: Course | (all p: Person| lone g: Grade | p->g in c.grades)

}


pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course
  
  	all s : Student | all c : Course |
  	s in c.grades.last implies (some p : Project | p in c.projects and p in s.projects)

}


pred inv14 {
	// A student cannot work with the same student in different projects
  	
    all x: Student | all col : Student - x | lone (x.projects & col.projects)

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
