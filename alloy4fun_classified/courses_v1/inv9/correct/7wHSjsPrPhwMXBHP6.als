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
  
    enrolled in Student -> Course
}


pred inv2 {
	// Only professors can teach courses
  
  
  
  
  
  
  
	teaches in Professor -> Course
}


pred inv3 {
	// Courses must have teachers
    teaches in Professor some -> Course

}


pred inv4 {
	// Projects are proposed by one course
    
  
  Course <: projects in Course one -> Project 

  
  
}















pred inv5 {
	// Only students work on projects and 
	// projects must have someone working on them

  
  
  
  
  
  Person <: projects in Student some -> Project

}













pred inv6 {
	// Students only work on projects of courses they are enrolled in
  
  
  
  
   
  
  
  
  
   Person <: projects in enrolled.projects
	
}


pred inv7 {
	// Students work on at most one project per course
  
  
   all s: Student, c: s.enrolled | lone s.projects & c.projects
  
  
  
   
}


pred inv8 {
	// A professor cannot teach herself
 
  
  
  
  
  
  no iden & teaches.~enrolled

}


pred inv9 {
	// A professor cannot teach colleagues

  
  
  all disj prof1, prof2:Professor| (some prof1.teaches&prof2.teaches)=>((prof1 not in prof2.teaches.~enrolled) and (prof2 not in prof1.teaches.~enrolled)) 
  
  
  
  

	

}


pred inv10 {
	// Only students have grades

   grades in Course -> Student -> Grade 
  
  
  
  
  
  
  
  
  

}


pred inv11 {
	// Students only have grades in courses they are enrolled
   
    no s: Student, c: Course - s.enrolled | some c.grades[s]
  
  
  
  
  
  
  
  
  
  

}


pred inv12 {
  
  
  
  
  
  
  
  
  
	// Students have at most one grade per course
  
  
   
  
  
  grades in Course -> Student -> lone Grade

}


pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course
  
  
  
  
  
  
  
  
  
  
  
  
  
  all s: Student, c: Course | c.grades[s] = last 
  => some s.projects & c.projects 

}


pred inv14 {
	// A student cannot work with the same student in different projects
  
  
  
  
  
  
  
  
  
    
  
  
  
  
  
    all disj s1, s2 : Student | lone s1.projects & s2.projects
}


pred inv15 {
	// Students working on the same project in a course cannot have marks differing by more than one unit
  		all disj s1, s2 :  Student - Professor, p : s1.projects & s2.projects | (
		let c = ((Course <: projects).p) | (
  			c.grades[s1] = c.grades[s2].next  or  c.grades[s1] = c.grades[s2].prev  or  c.grades[s1] = c.grades[s2] ))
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
pred ODD_student { inv9 }
pred ODD_oracle { inv9o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
