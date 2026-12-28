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
    all p: Person | all c: p.enrolled | p in Student
}

pred inv2 {
    all p: Person | some p.teaches implies p in Professor
}

pred inv3 {
    all c: Course | some p: Professor | c in p.teaches
}

pred inv4 {
    all proj: Project | one c: Course | proj in c.projects
}

pred inv5 {
    all proj: Project | some s: Student | proj in s.projects and all p: Person | proj in p.projects implies p in Student
}

pred inv6 {
    all s: Student, proj: Project | proj in s.projects implies some c: Course | proj in c.projects and c in s.enrolled
}

pred inv7 {
    all s: Student, c: Course | #(s.projects & c.projects) <= 1
}

pred inv8 {
    all p: Professor, c: Course | c in p.teaches implies p not in c.grades.Person
}


pred inv9 {
}

pred inv10 {
}

pred inv11 {
}

pred inv12 {
}

pred inv13 {
}

pred inv14 {
}

pred inv15 {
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
pred ODD_student { inv8 }
pred ODD_oracle { inv8o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o }

run ODD_feasible { ODD_context } for 2
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 2
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 2
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 2
