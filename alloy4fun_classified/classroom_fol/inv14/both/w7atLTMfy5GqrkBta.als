/**
 * First-order logic revision exercises based on a simple model of a 
 * classroom management system.
 * 
 * The model has 5 unary predicates (sets), Person, Student, Teacher,
 * Group and Class, Student and Teacher a sub-set of Person. There are 
 * two binary predicates, Tutors a sub-set of Person x Person, and 
 * Teaches a sub-set of Person x Teaches. There is also a ternary 
 * predicate Groups, sub-set of Class x Person x Group.
 *
 * Solve the following exercises using only Alloy's first-order 
 * logic:
 *	- terms 't' are variables
 *	- atomic formulas are either term comparisons 't1 = t2' and 
 * 't1 != t2' or n-ary predicate tests 't1 -> ... -> tn in P' and 
 * 't1 -> ... -> tn not in P'
 *	- formulas are composed by 
 *		- Boolean connectives 'not', 'and', 'or' and 'implies'
 *		- quantifications 'all' and 'some' over unary predicates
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
	all p: Person | p in Student
}

/* There are no teachers. */
pred inv2 {
	no Teacher
}

/* No person is both a student and a teacher. */
pred inv3 {
	no p: Person | p in Student and p in Teacher
}


pred inv4 {
	all p: Person | p in Student or p in Teacher
}


pred inv5 {
	some t: Teacher | #t.Teaches > 0
}


pred inv6 {
	all t: Teacher | #t.Teaches > 0
}


pred inv7 {
	all c: Class | some p: Person | p -> c in Teaches
}


pred inv8 {
	all t: Teacher | #t.Teaches < 2
}


pred inv9 {
	
}


pred inv10 {
	
}


pred inv11 {
	all c: Class | #c.Groups > 0 implies (some t: Teacher | t -> c in Teaches)
}


pred inv12 {
	
}


pred inv13 {
	
}


pred inv14 {
	all c: Class, s: Student | some t: Teacher | t -> c in Teaches and s in t.Tutors
}


pred inv15 {
	
}

//SECRET
pred inv14o {
	all c:Class,p:Person | p in (c.Groups).Group implies Teaches.c -> p in Tutors
}

// --- Output Directed Debugging (ODD) Comparisons ---
pred ODD_student { inv14 }
pred ODD_oracle { inv14o }
pred ODD_context { }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
