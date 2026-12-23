// Submission bTkPs89C4NBzhNcmq; model trash_rl; target inv10
// Original bounds: for 4.
// The exact original comparison context, including feedback instrumentation, is preserved.
/**
 * Relational logic revision exercises based on a simple model of a 
 * file system trash can.
 * 
 * The model has 3 unary predicates (sets), File, Trash and
 * Protected, the latter two a sub-set of File. There is a binary 
 * predicate, link, a sub-set of File x File.
 *
 * Solve the following exercises using Alloy's relational logic, which
 * extends first-order logic with:
 *	- expression comparisons 'e1 in e2' and 'e1 = e2'
 *	- expression multiplicity tests 'some e', 'lone e', 'no e' and 'one e'
 *	- binary relational operators '.', '->', '&', '+', '-', ':>' and '<:' 
 *	- unary relational operators '~', '^' and '*'
 *	- definition of relations by comprehension
 **/

/* The set of files in the file system. */
sig File {
  	/* A file is potentially a link to other files. */
	link : set File
}
/* The set of files in the trash. */
sig Trash in File {}
/* The set of protected files. */
sig Protected in File {}

/* The trash is empty. */
pred inv1 {

  
  all f : File | f not in Trash
 
  
  no Trash
  
}

/* All files are deleted. */
pred inv2 {
  
  
	all f : File | f in Trash 
  
  
  
   File in Trash
  
}

/* Some file is deleted. */
pred inv3 {
  
  
  
  some f : File | f in Trash 

  
  some Trash 

}

/* Protected files cannot be deleted. */
pred inv4 {
  
   
	all p : Protected | p not in Trash 
    
  
  no Protected & Trash

}

/* All unprotected files are deleted.. */
pred inv5 {

  
  
   
	all f: File | f not in Protected implies f in Trash
  
  
  
  
  (File - Protected) in Trash
}

/* A file links to at most one file. */
pred inv6 {
  
  
  
   
	
  all f,f1,f2 : File | f->f1 + f->f2 in link implies f1=f2
  
  
  
	all f : File | lone f.link  
}

/* There is no deleted link. */
pred inv7 {
  
  
   
   all f : File | all f1 : f.link | f1 not in Trash
  
  
   no File.link & Trash
  

}

/* There are no links. */
pred inv8 {
  
  
  
  all f : File | all f1 : f.link | no f1
    
  
  
  no File.link
}

/* A link does not link to another link. */
pred inv9 {
  
  
   
   all f : File | all f1 : f.link | no f1.link
  
  
  
   no File.link.link
  

}

/* If a link is deleted, so is the file it links to. */
pred inv10 {
  
  
  
   
  	all f : File | f in Trash implies f.link in Trash

    
  
	Trash.link in Trash  
  

  
  
  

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
