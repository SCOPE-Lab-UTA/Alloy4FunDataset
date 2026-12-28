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
	all c : Course | c.~enrolled in Student  
}


pred inv2 {
	// Only professors can teach courses
	all c : Course | c.~teaches in Professor
}


pred inv3 {
	// Courses must have teachers
	all c : Course | some p : Professor | c in p.teaches
}


pred inv4 {
	// Projects are proposed by one course
	all p : Project | one c : Course | p in c.projects
}


pred inv5 {
	// Only students work on projects and 
  	all p : Person | #p.projects > 0 implies p in Student
	// projects must have someone working on them
	all p : Project | some s : Student | p in s.projects
}


pred inv6 {
	// Students only work on projects of courses they are enrolled in
	all s : Student | s.projects in s.enrolled.projects 
}


pred inv7 {
	// Students work on at most one project per course
	no s : Student | some c : Course | #(c.projects & s.projects) > 1
}


pred inv8 {
	// A professor cannot teach herself
	no p : Professor | some p.enrolled & p.teaches
}


pred inv9 {
	// A professor cannot teach colleagues
	 all disj p1,p2 : Professor | p1.teaches & p2.teaches != none implies 				p1.teaches & p2.enrolled = none 
  		
}


pred inv10 {
	// Only students have grades
	all c: Course | c.grades in Student -> Grade
}


pred inv11 {
	// Students only have grades in courses they are enrolled
	no s : Student | some c : Course - s.enrolled | #c.grades[s] > 0
}


pred inv12 {
	// Students have at most one grade per course
	all c : Course , s : Student | #c.grades[s] < 2
}


pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course
  all c: Course |
        all s: Student | let map = Grade -> Int | 
            
            (#c.grades[s] > 0 and 
             no s2: Student | #c.grades[s2] > 0 and 
              c.grades[s2].map >= c.grades[s].map) =>
            
            some c.projects & s.projects
  			
}


pred inv14 {
	// A student cannot work with the same student in different projects
	all disj s1,s2 : Student | #(s1.projects & s2.projects) < 2
}


pred inv15 {
	// Students working on the same project in a course cannot have marks differing by more than one unit
	let map = Grade -> Int |
  	all disj s1,s2 : Student , c : s1.enrolled | (c in s2.enrolled and
  		#(s1.projects & s2.projects & c.projects) > 0) 
  		implies 
  		(c.grades[s1].map[] - c.grades[s2].map[] < 2 and
        c.grades[s1].map[] - c.grades[s2].map[] > -2)
  		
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
pred ODD_student { inv13 }
pred ODD_oracle { inv13o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o and inv10o and inv11o and inv12o }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
