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
  all x:Person-Student, y:Course | x->y not in enrolled
	// Only students can be enrolled in courses

}


pred inv2 {
  all x:Person-Professor, y:Course | x->y not in teaches
	// Only professors can teach courses

}


pred inv3 {
  all x:Course | some y:Professor | y->x in teaches
	// Courses must have teachers

}


pred inv4 {
  all x:Project | one y:Course | y->x in projects
	// Projects are proposed by one course

}


pred inv5 {
  all x:Person-Student, y:Project | x->y not in projects
  all x:Project | some y:Person | y->x in projects
	// Only students work on projects and 
	// projects must have someone working on them

}


pred inv6 {
 
	// Students only work on projects of courses they are enrolled in

}


pred inv7 {
  all x:Course, z:Student | lone(z.projects & x.projects)
	// Students work on at most one project per course

}


pred inv8 {
  
  all p:Professor | no (p.teaches & p.enrolled)
	// A professor cannot teach herself

}


pred inv9 {
  
	// A professor cannot teach colleagues

}


pred inv10 {
  all x:Person-Student, y:Course, z:Grade | y->x->z not in grades
	// Only students have grades

}


pred inv11 {
  all x:Student, y:Course, z:Grade | x->y not in enrolled implies y->x->z not in grades
	// Students only have grades in courses they are enrolled

}


pred inv12 {
  all x: Student, y:Course | lone z:Grade | y->x->z in grades
	// Students have at most one grade per course

}


pred inv13 {

	// A student with the highest mark in a course must have worked on a project on that course

}


pred inv14 {
    all x,y:Student, p:Project | (x->p in projects and y->p in projects and x!=y) implies (all p1:Project-p | x->p1 not in projects or y->p1 not in projects)
	// A student cannot work with the same student in different projects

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
