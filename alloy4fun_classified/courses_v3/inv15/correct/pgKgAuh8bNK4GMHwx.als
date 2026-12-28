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
	all x: Person | all c: Course | c in x.enrolled implies x in Student
}


pred inv2 {
	// Only professors can teach courses
	all x: Person | all c: Course | c in x.teaches implies x in Professor
}


pred inv3 {
	// Courses must have teachers
	all c: Course | some x: Person | c in x.teaches
}


pred inv4 {
	// Projects are proposed by one course
	all p: Project | one c: Course | p in c.projects
}


pred inv5 {
	// Only students work on projects and 
	// projects must have someone working on them
  	all p: Project | some x: Person | p in x.projects
  	all p: Project | all x: Person | p in x.projects implies x in Student
}


pred inv6 {
	// Students only work on projects of courses they are enrolled in
	all p: Project | all x: Student | all c: Course | p in x.projects and p in c.projects implies c in x.enrolled
}


pred inv7 {
	// Students work on at most one project per course
	all x: Student | all c: Course | all disj p1, p2: Project |
  		p1 in c.projects and
  		p2 in c.projects and
  		c in x.enrolled implies
  			not (p1 in x.projects and p2 in x.projects)
}


pred inv8 {
	// A professor cannot teach herself
	all x: Person | all c: Course | c in x.enrolled implies not c in x.teaches
}


pred inv9 {
	// A professor cannot teach colleagues
  	
    
  	all x1, x2: Person | all c1, c2: Course | 
  		c1 in x1.teaches and 
  		c1 in x2.teaches and
  		c2 in x1.teaches implies c2 not in x2.enrolled
}


pred inv10 {
	// Only students have grades
  	all c: Course | all g: Grade | c.grades.g in Student

}


pred inv11 {  	
	
	all x: Student | all c: Course | all g: Grade | 
  		c->x->g in grades implies c in x.enrolled
}


pred inv12 {
	// Students have at most one grade per course
	all x: Student | all c: Course | lone x.(c.grades)
}


pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course
	all x: Person | all c: Course | last in x.(c.grades) implies some c.projects & x.projects
}


pred inv14 {
	// A student cannot work with the same student in different projects
	all disj x1, x2: Student | lone x1.projects & x2.projects
}


pred inv15 {  	
	// Students working on the same project in a course cannot have marks differing by more than one unit
  
  all c : Course, disj x1,x2 : Student, gx1 : x1.(c.grades), gx2 : x2.(c.grades) |
	  (some c.projects & x1.projects & x2.projects) implies gx1 in gx2.(prev+iden+next)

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
