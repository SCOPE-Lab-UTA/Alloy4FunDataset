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
  	

	// Only students can be enrolled in courses
all p:Person, c:Course | c in p.enrolled implies p in Student
}


pred inv2 {
  	
	// Only professors can teach courses

all c:Course, p:Person | c in p.teaches implies p in Professor


}


pred inv3 {
	// Courses must have teachers
  	
  
all c:Course |some p:Professor | c in p.teaches

}


pred inv4 {
	// Projects are proposed by one course
  	
	// Projects are proposed by one course
all p:Project | one c:Course | p in c.projects
}


pred inv5 {
  	// projects must have someone working on them
	// Only students work on projects and 

  	
  	


	// projects must have someone working on them
  	// Only students work on projects and 
all pr:Project | some s:Student |  pr in s.projects 
all p:Person, pr:Project|pr in p.projects implies p in Student


}


pred inv6 {
	// Students only work on projects of courses they are enrolled in
  	
  	

	// Students only work on projects of courses they are enrolled in

all per:Person, p:Project| some c:Course | p in per.projects implies (p in c.projects and c in per.enrolled)

}


pred inv7 {
  
  
	// Students work on at most one project per course
  all s:Student , c1,c2:Course, p1,p2:Project | (p1 in s.projects and p2 in s.projects and p1!=p2) implies ( p1 in c1.projects and p2 in c2.projects and c2!=c1 )



	// Students work on at most one project per course
  
   
	
     
   
  	

}


pred inv8 {
	// A professor cannot teach herself
  	all p1 : Professor | all c1:Course |
  	p1->c1 in teaches implies p1->c1 not in enrolled

}


pred inv9 {
    
    all p1,p2 : Professor | all c1:Course |
      (p1!=p2 and p1->c1 in teaches and p2->c1 in teaches) implies 
       (all c2 : Course | p1->c2 in teaches implies p2->c2 not in enrolled)
}


pred inv10 {
	// Only students have grades
  	all p1 : Person | all c1 : Course | all g1 : Grade|
  	(c1->p1->g1 in grades) implies (p1 in Student)

}


pred inv11 {
	// Students only have grades in courses they are enrolled
  	all p1 : Student | all c1 : Course | all g1 : Grade|
  	(c1->p1->g1 in grades) implies (p1->c1 in enrolled)

}


pred inv12 {
	// Students have at most one grade per course
  	all p1 : Student | all c1 : Course |
  	(p1->c1 in enrolled) implies (lone g1 : Grade | c1->p1->g1 in grades) 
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
pred ODD_student { inv7 }
pred ODD_oracle { inv7o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o }

run ODD_feasible { ODD_context } for 2
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 2
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 2
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 2
