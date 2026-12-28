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
	all person : Person | all course: Course | course in person.enrolled implies person in Student
}


pred inv2 {
	// Only professors can teach courses
	all person : Person | all course: Course | course in person.teaches implies person in Professor
}


pred inv3 {
	// Courses must have teachers
	all course : Course | course in Person.teaches
}


pred inv4 {
	// Projects are proposed by one course
	all p: Project | one course : Course | p in course.projects
}


pred inv5 {
	// Only students work on projects and 
	// projects must have someone working on them
  	all person : Person - Student | person.projects = none
  	all project: Project | project in Student.projects 

}


pred inv6 {
	// Students only work on projects of courses they are enrolled in
  	all person : Student | all project : Project | all course : Course | (project in person.projects and project in course.projects) implies course in person.enrolled
  
}


pred inv7 {
	// Students work on at most one project per course
	all person : Student | all project1, project2 : Project | all course : Course | ((project1 + project2) in person.projects and (project1 + project2) in course.projects) implies project1 = project2
}


pred inv8 {
	// A professor cannot teach herself
	all person : Professor | all course : Course | course in person.teaches implies course not in person.enrolled
}

pred inv9 {
	// A professor cannot teach colleague
	all p1,p2 : Professor | all c1:Course | (p1!=p2 and p1->c1 in teaches and p2->c1 in teaches) implies 
    (all c2 : Course | p1->c2 in teaches implies p2->c2 not in enrolled)
}

pred inv10 {
	// Only students have grades
	all person : Person | all course : Course | all grade : Grade |(person->grade in course.grades) implies person in Student 
}


pred inv11 {
	// Students only have grades in courses they are enrolled
	all person : Student | all course : Course | all grade : Grade | (person->grade in course.grades) implies course in person.enrolled
}


pred inv12 {
	// Students have at most one grade per course
	all grade1, grade2: Grade | all person: Student | all course : Course | (person->grade1 + person->grade2) in course.grades implies grade1 = grade2
}


pred inv13 {
	// A student with the highest mark in a course must have worked on a project on that course
	all s : Student | all c : Course |
  	s in c.grades.last implies (some p : Project | p in c.projects and p in s.projects)
}


pred inv14 {
	// A student cannot work with the same student in different projects
	all student1, student2 : Student | all project1, project2: Project |((project1 + project2 ) in student1.projects and (project1 + project2 ) in student2.projects and student1 != student2) implies (project1 = project2)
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
pred ODD_student { inv13 }
pred ODD_oracle { inv13o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o and inv10o and inv11o and inv12o }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
