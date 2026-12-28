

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
all p : Person {
  (p in Student implies p not in Teacher)
  or
  (p in Teacher implies p not in Student)
  }
}
  
/* No person is neither a student nor a teacher. */
pred inv4 {
  all p: Person | (p in Teacher) or (p in Student)

}


pred inv5 {
  some t : Teacher, c : Class |
    t->c in Teaches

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
  all c1,c2 : Class | all t : Teacher | t->c1 in Teaches and t->c2 in Teaches implies c1=c2 

}

/* No class has more than a teacher assigned. */
pred inv9 {
  all c : Class | all t1,t2 : Teacher | t1->c in Teaches and t2->c in Teaches implies t1=t2

}

/* For every class, every student has a group assigned. */
pred inv10 {
  all c : Class | all s : Student | some g : Group | c->s->g in Groups
 
}

/* A class only has groups if it has a teacher assigned. */
pred inv11 {
  all c : Class | some g : Group | some t, p : Person | (c->p->g in Groups) implies (t->c in Teaches and t in Teacher)
 
}

/* Each teacher is responsible for some groups. */ 
pred inv12 {
  all t : Teacher, c : Class | some g : Group, p : Person | p in Group implies t->c in Teaches
 
}

/* Only teachers tutor, and only students are tutored. */
pred inv13 {
  all p1,p2 : Person | (p1->p2 in Tutors) implies (p1 in Teacher and p2 in Student)

}


pred inv14 {
	all c : Class , s, t : Person | all g : Group | 
    ((c->s->g in Groups) and (t->c in Teaches)) implies t->s in Tutors

}


pred inv15 {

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
pred ODD_student { inv1 }
pred ODD_oracle { inv1o }
pred ODD_context { }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
