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
    all p:Person | all c:Course | p->c in enrolled implies p in Student
}


pred inv2 {
	// Only professors can teach courses
	all p:Person | all c:Course | p->c in teaches implies p in Professor
}


pred inv3 {
	// Courses must have teachers
	all c:Course | some p:Professor | p->c in teaches
}


pred inv4 {
	// Projects are proposed by one course
	all p:Project | one c:Course | c->p in projects
}


pred inv5 {
	// Only students work on projects and 
	// projects must have someone working on them
	all p:Person | all pr:Project | p->pr in projects implies p in Student
  all pr:Project | some s:Student | s->pr in projects  
}


pred inv6 {
	// Students only work on projects of courses they are enrolled in
	all s1:Student | all pr:Project | s1->pr in projects implies ( some c:Course | s1->c in enrolled and c->pr in projects )
}


pred inv7 {
	// Students work on at most one project per course
	all s:Student | all c1:Course | all z,w:Project | s->z in projects and s ->w in projects and c1->z in projects and c1->w in projects implies z=w
}


pred inv8 {
	// A professor cannot teach herself
	all p1:Professor, z:Student | all c:Course | p1->c in teaches and z->c in enrolled implies p1 != z
}


pred inv9 {
	// A professor cannot teach colleagues
	all p1,p2:Professor, c1,c2:Course| p1->c1 in teaches and p2->c2 in enrolled and p1 != p2 implies c1 != c2 
}


pred inv10 {
	// Only students have grades
    no Course.grades & (Person-Student)->Grade
}


pred inv11 {
	// Students only have grades in courses they are enrolled
	all s:Student | no s->Grade & (Course-s.enrolled).grades
}


pred inv12 {
	// Students have at most one grade per course

}


pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course

}


pred inv14 {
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
pred ODD_student { inv11 }
pred ODD_oracle { inv11o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o and inv10o }

run ODD_feasible { ODD_context } for 2
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 2
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 2
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 2
