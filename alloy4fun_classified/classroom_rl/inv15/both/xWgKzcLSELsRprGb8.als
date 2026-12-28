

/* The registered persons. */
sig Person  {
	/* Each person tutors a set of persons. */
	Tutors : set Person,
	/* Each person teaches a set of classes. */
	Teaches : set Class
}

/* The registered groups. */
sig Group {}

/* The registered classes. */
sig Class  {
	/* Each class has a set of persons assigned to a group. */
	Groups : Person -> Group
}

/* Some persons are teachers. */
sig Teacher in Person  {}

/* Some persons are students. */
sig Student in Person  {}

/* Every person is a student. */
pred inv1 {
	all p : Person | p in Student
}

/* There are no teachers. */
pred inv2 {
	all p : Person | p not in Teacher
}

/* No person is both a student and a teacher. */
pred inv3 {
	all p : Person | p in Student => p not in Teacher || p in Teacher => p not in Student
}

/* No person is neither a student nor a teacher. */
pred inv4 {
	all p : Person | p in Student || p in Teacher
}


pred inv5 {
	some c : Class, t : Teacher | t->c in Teaches
}

/* Every teacher has classes assigned. */
pred inv6 {
	all t : Teacher | some c : Class | t->c in Teaches
}

/* Every class has teachers assigned. */
pred inv7 {
	all c : Class | some t : Teacher | t->c in Teaches
}

/* Teachers are assigned at most one class. */
pred inv8 {
 	all t : Teacher, c, c1 : Class | t->c in Teaches and t->c1 in Teaches => c = c1 
}

/* No class has more than a teacher assigned. */
pred inv9 {
	all c : Class, t, t1 : Teacher | t->c in Teaches and t1->c in Teaches => t = t1 
} 

/* For every class, every student has a group assigned. */
pred inv10 {
	all c : Class, s : Student | some g : Group | c->s->g in Groups 
}

/* A class only has groups if it has a teacher assigned. */
pred inv11 {
	all c : Class | some t : Teacher | t->c not in Teaches => (some p : Person, g : Group | c->p->g not in Groups)
}

/* Each teacher is responsible for some groups. */
pred inv12 {
	all t : Teacher | some c : t.Teaches | some c.Groups 
}

/* Only teachers tutor, and only students are tutored. */
pred inv13 {
	all p : Person, t : p.Tutors | p->t in Tutors => p in Teacher && t in Student 
}


pred inv14 {
 
}


pred inv15 {
	all p : Person | some t : Teacher | p->t in Tutors or p->t in Tutors.Tutors or p->t in Tutors.Tutors.Tutors
}

//SECRET
pred inv1o {
	Person in Student
}

//SECRET
pred inv2o {
	no Teacher
}

//SECRET
pred inv3o {
	no Student & Teacher
}

//SECRET
pred inv4o {
	Person in Student + Teacher
}

//SECRET
pred inv5o {
	some Teacher.Teaches
}

//SECRET
pred inv6o {
	all t:Teacher | some t.Teaches
}

//SECRET
pred inv7o {
	all c:Class | some Teacher&Teaches.c
}

//SECRET
pred inv8o {
	all t:Teacher | lone t.Teaches
}

//SECRET
pred inv9o {
	all c:Class | lone Teacher&Teaches.c
}

//SECRET
pred inv10o {
	all c:Class,s:Student | some s.(c.Groups)
}

//SECRET
pred inv11o {
	all c:Class | some c.Groups implies some Teacher&Teaches.c
}

//SECRET
pred inv12o {
	all x:Teacher | some x.Teaches.Groups
}

//SECRET
pred inv13o {
	Tutors in Teacher -> Student
}

//SECRET
pred inv14o {
	all c:Class,s:Student | s in (c.Groups).Group implies (Teacher&Teaches.c) -> s in Tutors
}

//SECRET
pred inv15o {
	all p:Person | some Teacher&(^Tutors).p
}

// --- Output Directed Debugging (ODD) Comparisons ---
pred ODD_student { inv15 }
pred ODD_oracle { inv15o }
pred ODD_context { }

run ODD_feasible { ODD_context } for 0 but 4 Person
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 0 but 4 Person
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 0 but 4 Person
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 0 but 4 Person
