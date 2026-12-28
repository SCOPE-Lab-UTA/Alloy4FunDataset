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
  all p : Person | all c : Course | c in p.enrolled implies p in Student
}


pred inv2 {
  all p : Person | all c : Course | c in p.teaches implies p in Professor
	// Only professors can teach courses

}


pred inv3 {
  all c : Course | some p : Professor | c in p.teaches
	// Courses must have teachers

}


pred inv4 {
  all p : Project | one c : Course | p in c.projects
	// Projects are proposed by one course

}


pred inv5 {
  all p : Person |all pro : Project |pro in p.projects implies p in Student
  all pro : Project | some p : Person | pro in p.projects
	// Only students work on projects and 
	// projects must have someone working on them

}


pred inv6 {
  all s : Student| all p : Project | p in s.projects implies p in s.enrolled.projects
	// Students only work on projects of courses they are enrolled in

}


pred inv7 {
  all s : Student | all c : Course | lone p : Project| p in s.projects and c in s.enrolled and p in c.projects 
	// Students work on at most one project per course

}


pred inv8 {
  all p: Professor | all c : Course | c in p.teaches implies c not in p.enrolled 
	// A professor cannot teach herself

}


pred inv9 {
  all p1,p2: Professor | all c1,c2 : Course | c1 in p1.teaches and c1 in p2.teaches and c2 in p1.teaches and p1 != p2  implies c2 not in p2.enrolled
	// A professor cannot teach colleagues

}


pred inv10 {
  all c : Course | all p : Person | p in c.grades.Grade implies p in Student
	// Only students have grades

}


pred inv11 {
  all c : Course | all p : Student | p in c.grades.Grade implies c in p.enrolled
	// Students only have grades in courses they are enrolled

}


pred inv12 {
  all c : Course | all s : Student  | lone g : Grade | (s->g) in c.grades
	// Students have at most one grade per course

}


pred inv13 {
  all s : Student |all c : Course | s in c.grades.last implies c.projects&s.projects != none
	// A student with the highest mark in a course must have worked on a project on that course

}


pred inv14 {
  all p1 : Project | all s1,s2 : Student | p1 in s1.projects&s2.projects and s1 != s2 implies s1.projects&s2.projects-p1 = none
	// A student cannot work with the same student in different projects

}


pred inv15 {
  all s1,s2 : Student | all p : Project| all c : Course | p in s1.projects&s2.projects and p in c.projects and
  s1!=s2 implies (all g1,g2 : Grade | g1 in s1.(c.grades) and g2 in s2.(c.grades) implies (g1=prev[g2] or g2=prev[g1]or
  g1=g2))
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
pred ODD_student { inv15 }
pred ODD_oracle { inv15o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o and inv10o and inv11o and inv12o and inv13o and inv14o }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
