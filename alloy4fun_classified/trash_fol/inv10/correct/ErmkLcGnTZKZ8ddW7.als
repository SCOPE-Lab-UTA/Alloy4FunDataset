// Submission ErmkLcGnTZKZ8ddW7; model trash_fol; target inv10
// Original bounds: for 4.
// The exact original comparison context, including feedback instrumentation, is preserved.



sig File {
  	
	link : set File
}


sig Trash in File {}


sig Protected in File {}


pred inv1 {
	not some f : File | f in Trash
}


pred inv2 {
	all f : File | f in Trash
}


pred inv3 {
	some f : File | f in Trash
}


pred inv4 {
	all p : Protected | p not in Trash
}


pred inv5 {
	all f : File | (f not in Protected) => (f in Trash)
}


pred inv6 {
	all l, f1, f2 : File | (l->f1 in link) and (l->f2 in link) => f1 = f2
}


pred inv7 {
	not some l, f : File | (l->f in link) and (f in Trash)
}


pred inv8 {
	not some l, f : File | l->f in link
}


pred inv9 {
	not some l1, l2, f : File | (l1->l2 in link) and (l2->f in link)
}


pred inv10 {
	all l, f : File | (l->f in link) and (l in Trash) => (f in Trash)
}

// Original hidden exercise declarations:
//SECRET
pred inv1o {
	no Trash
}

//SECRET
check inv1Ok {inv1 iff inv1o} for 4

//SECRET
pred inv2o {
	File in Trash
}

//SECRET
check inv2Ok {inv2 iff inv2o} for 4

//SECRET
pred inv3o {
	some Trash
}

//SECRET
check inv3Ok {inv3 iff inv3o} for 4

//SECRET
pred inv4o {
	no Trash & Protected
}

//SECRET
check inv4Ok {inv4 iff inv4o} for 4

//SECRET
pred inv5o {
	File = Trash + Protected
}

//SECRET
check inv5Ok {inv5 iff inv5o} for 4

//SECRET
pred inv6o {
	link in File -> lone File
}

//SECRET
check inv6Ok {inv6 iff inv6o} for 4

//SECRET
pred inv7o {
	no File.link & Trash
}

//SECRET
check inv7Ok {inv7 iff inv7o} for 4

//SECRET
pred inv8o {
	no link
}

//SECRET
check inv8Ok {inv8 iff inv8o} for 4

//SECRET
pred inv9o {
	no link.link
}

//SECRET
check inv9Ok {inv9 iff inv9o} for 4

//SECRET
pred inv10o {
	all f : File | f in Trash implies f.link in Trash
}

//SECRET
check inv10Ok {inv10 iff inv10o} for 4

// Only this invariant is classified by the following commands:
pred ODD_student { inv10 }
pred ODD_oracle { inv10o }
pred ODD_context { no none }
run ODD_feasible { ODD_context } for 4
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 4
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 4
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 4
