/**
 * Relational logic revision exercises based on a simple model of a 
 * classroom management system.
 * 
 * The model has 5 unary predicates (sets), Person, Student, Teacher,
 * Group and Class, Student and Teacher a sub-set of Person. There are 
 * two binary predicates, Tutors a sub-set of Person x Person, and 
 * Teaches a sub-set of Person x Teaches. There is also a ternary 
 * predicate Groups, sub-set of Class x Person x Group.
 *
 * Solve the following exercises using Alloy's relational logic, which
 * extends first-order logic with:
 *	- expression comparisons 'e1 in e2' and 'e1 = e2'
 *	- expression multiplicity tests 'some e', 'lone e', 'no e' and 'one e'
 *	- binary relational operators '.', '->', '&', '+', '-', ':>' and '<:' 
 *	- unary relational operators '~', '^' and '*'
 *	- definition of relations by comprehension
 **/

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
	all p:Person | p in Student
}

/* There are no teachers. */
pred inv2 {
	not some p:Person | p in Teacher 
}

/* No person is both a student and a teacher. */
pred inv3 {
	not some p:Person | p in Student and p in Teacher
}

/* No person is neither a student nor a teacher. */
pred inv4 {
	all p: Person | p in Teacher or p in Student
}

/* There are some classes assigned to teachers. */
pred inv5 {
	some c:Class, t:Teacher | t->c in Teaches
}

/* Every teacher has classes assigned. */
pred inv6 {
	all t:Teacher | some c:Class | t->c in Teaches
}

/* Every class has teachers assigned. */
pred inv7 {
	all c:Class | some t:Teacher | t->c in Teaches
}

/* Teachers are assigned at most one class. */
pred inv8 {
	all t:Teacher | all c1, c2:Class | t->c1 in Teaches and t->c2 in Teaches implies c1 = c2
}

/* No class has more than a teacher assigned. */
pred inv9 {
	all t1, t2:Teacher | all c:Class | t1->c in Teaches and t2->c in Teaches implies t1 = t2
}

/* For every class, every student has a group assigned. */
pred inv10 {
	all c:Class | all s:Student | some g:Group | c->s->g in Groups
}

/* A class only has groups if it has a teacher assigned. */
pred inv11 {
	all c:Class, s:Person, g:Group | c->s->g in Groups implies (some t:Teacher | t->c in Teaches)
}

/* Each teacher is responsible for some groups. */
pred inv12 {
	all t:Teacher | some p:Person, c:Class, g:Group |  t->c in Teaches and c->p->g in Groups 
}

/* Only teachers tutor, and only students are tutored. */
pred inv13 {
  all p1, p2:Person | (p1->p2 in Tutors implies p1 in Teacher and p2 in Student)

}

/* Every student in a class is at least tutored by all the teachers
 * assigned to that class. */
pred inv14 {
	all s:Student, c:Class, t:Teacher, g:Group | (t->c in Teaches and c->s->g in Groups) implies t->s in Tutors
}

/* The tutoring chain of every person eventually reaches a Teacher. */
pred inv15 {
	all p1, p2:Person | 
		(p2->p1 in Tutors and p2 in Student implies some p3:Person | p3->p2 in Tutors) 
  		and
  		(p2->p1 in Tutors and p2 in Teacher implies not some p3:Person | p3->p2 in Tutors) 
  		and
  		(p1->p2 in Tutors implies p1 in Teacher and p2 in Student)
 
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
