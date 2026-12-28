


open util/ordering[Grade]





sig Person {
  teaches : set Course,
  enrolled : set Course,
  projects : set Project
}

sig Professor, Student in Person {}

sig Course {
  projects : set Project,
  grades : Person -> Grade
}

sig Project {}

sig Grade {}






pred inv1 {
  (enrolled . Course) in Student
}


pred inv2 {
  (teaches . Course) in Professor
}


pred inv3 {
  Course in (Person . teaches)
}


pred inv4 {
  (this/Course <: projects) in Course one -> Project
}



pred inv5 {
  (this/Person <: projects) in Student some -> Project
}


pred inv6 {
  all s : Student |
  (s . (this/Person <: projects) . ~(this/Course <: projects))
  in s . enrolled
}


pred inv7 {
  all c:Course, s:Student | lone (s.projects) & (c.projects)
}


pred inv8 {
  all p : Professor | p not in (p . teaches . ~enrolled)
}


pred inv9 {
  all p : Professor, c : p . teaches |
  no (c . ~teaches - p) & (p . teaches . ~enrolled)
}


pred inv10 {
  grades in Course -> Student -> Grade
}


pred inv11 {
  all s : Student | (grades . Grade . s) in (s . enrolled)
}


pred inv12 {
  all s : Student, c : Course | lone s . (c . grades)
}

// A student with the highest mark in a course must have worked on a project on

pred inv13 {
  
  
  
  
}


pred inv14 {
  all disj s1, s2 : Student | lone (s1 . projects & s2 . projects)
}

// Students working on the same project in a course cannot have marks differing

pred inv15 {
  all c : Course, p : c . projects, disj s1, s2 : p . ~(Person <: projects) |
  (s1 . (c . grades)) . prev =  (s2 . (c . grades)) or
  (s2 . (c . grades)) . prev =  (s1 . (c . grades))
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
