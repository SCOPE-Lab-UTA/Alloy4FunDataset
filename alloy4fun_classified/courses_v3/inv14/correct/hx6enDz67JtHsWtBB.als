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
	all p : Person, c : Course | (p->c in enrolled) implies p in Student
	
}


pred inv2 {
	all p : Person, c : Course | (p->c in teaches) implies p in Professor

}


pred inv3 {
	
	all c : Course | some p : Professor | p->c in teaches

}


pred inv4 {
	all p : Project | some c : Course | c->p in projects
	all p : Project, c1,c2 : Course | (c1->p in projects and c2->p in projects) implies c1=c2

}


pred inv5 {
	all x : Project, y : Person | y->x in projects implies y in Student
	all x : Project | some y : Person | y->x in projects

}


pred inv6 {
	all x : Project, y : Person | y->x in projects implies (some z :Course | z->x in projects and y->z in enrolled)

}


pred inv7 {
	// Students work on at most one project per course
	all x : Student, p1,p2 : Project, c : Course | (x->p1 in projects and x->p2 in projects and c->p1 in projects and c->p2 in projects) implies(p1=p2)

}


pred inv8 {
	all p : Professor, c : Course | p->c in teaches implies (not p->c in enrolled) 

}


pred inv9 {
	// A professor cannot teach colleagues
all p1,p2 : Person, c : Course | (p1->c in teaches and p1 in Professor and p2->c in enrolled) implies (not p2 in Professor) 		
}


pred inv10 {
	// Only students have grades
  all c : Course, g : Grade, p : Person | c->p->g in grades implies p in Student

}


pred inv11 {
	all c : Course, g : Grade, s : Student | c->s->g in grades implies s->c in enrolled

}


pred inv12 {
all c : Course, g1,g2 : Grade, s : Student | (c->s->g1 in grades and c->s->g2 in grades) implies (g1=g2)

}


pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course

}


pred inv14 {
	all s1,s2 : Student, p1,p2 : Project | (not s1=s2 and not p1=p2 and s1->p1 in projects and s2->p1 in projects and s1->p2 in projects) implies (not s2->p2 in projects)	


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
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o and inv10o and inv11o and inv12o and inv13o and no grades }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
