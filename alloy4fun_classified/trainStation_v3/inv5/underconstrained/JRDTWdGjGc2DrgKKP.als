// Submission JRDTWdGjGc2DrgKKP; model trainStation_v3; target inv5
// Original bounds: for 4.
// The exact original comparison context, including feedback instrumentation, is preserved.
sig Track {
	succs : set Track,
	signals : set Signal
}
sig Junction, Entry, Exit in Track {}

sig Signal {}
sig Semaphore, Speed extends Signal {}
// Specify the following properties
// You can check their correctness with the different commands and
// when specifying each property you can assume all the previous ones to be true

pred inv1 {
	// The station has at least one entry and one exit
	some Entry and some Exit
}


pred inv2 {
	// Signals belong to one track
	all s : Signal | one signals.s
}


pred inv3 {
	// Exit tracks are those without successor
  	no Exit.succs
  
  	all t : Track | no t.succs implies t in Exit
}


pred inv4 {
	// Entry tracks are those without predecessors
	no Track.^succs & Entry
  
  	all t : Track | t not in Track.^succs implies t in Entry
}


pred inv5 {
	// Junctions are the tracks with more than one predecessor
	all j : Junction | some p1, p2 : Track | p1 != j and p2 != j and j in p1.succs and j in p2.succs
  
  	all j : Track | some p1, p2 : Track | p1 != j and p2 != j and j in p1.succs and j in p2.succs implies j in Junction
}

pred inv6 {
	// Entry tracks must have a speed signal
	all e : Entry | e.signals & Speed not = none
}


pred inv7 {
	// The station has no cycles
	no t : Track | t in t.^succs
}


pred inv8 {
	// It should be possible to reach every exit from every entry
	all e : Entry | Exit & (e + e.^succs) = Exit
}


pred inv9 {
	// Tracks not followed by junctions do not have semaphores
	all t : Track | no t.succs & Junction implies no t.signals & Semaphore
}


pred inv10 {
	// Every track before a junction has a semaphore
	all t : Track | some t.succs & Junction implies some t.signals & Semaphore
}

// Original hidden exercise declarations:
//SECRET
abstract one sig RejectedBy {}

//SECRET
sig ThisShouldBeRejected, ThisShouldBeAccepted extends RejectedBy {}

//SECRET
let verify[s,o] { (some ThisShouldBeRejected iff (s and not o)) implies (s iff o) }

//SECRET
let verifypre[p,s,o] { (some ThisShouldBeRejected iff (s and not o)) and p implies (s iff o) }

//SECRET
pred inv1o {
	some Entry
	some Exit
}

//SECRET
check inv1 {
	verifypre[no Signal and no succs,inv1,inv1o]
} for 2

//SECRET
pred inv2o {
	all s : Signal | one signals.s
}

//SECRET
check inv2 {
	verifypre[no succs and inv1o,inv2,inv2o]
} for 2

//SECRET
pred inv3o {
	all t : Track | t in Exit iff no t.succs
}

//SECRET
check inv3 {
	verifypre[no Signal and inv1o and inv2o,inv3,inv3o]
} for 2

//SECRET
pred inv4o {
	all t : Track | t in Entry iff no succs.t
}

//SECRET
check inv4 {
	verifypre[no Signal and inv1o and inv2o and inv3o,inv4,inv4o]
} for 2

//SECRET
pred inv5o {
	all t : Track | t not in Junction iff lone succs.t
}

//SECRET
check inv5 {
	verifypre[no Signal and inv1o and inv2o and inv3o and inv4o,inv5,inv5o]
} for 4

//SECRET
pred inv6o {
	all t : Entry | some t.signals & Speed
}

//SECRET
check inv6 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o,inv6,inv6o]
} for 4

//SECRET
pred inv7o {
	no t : Track | t in t.^succs
}

//SECRET
check inv7 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and inv6o,inv7,inv7o]
} for 4

//SECRET
pred inv8o {
	all e : Entry, x : Exit | x in e.*succs
}

//SECRET
check inv8 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o,inv8,inv8o]
} for 4

//SECRET
pred inv9o {
	all t : Track | no t.succs & Junction implies no t.signals & Semaphore
}

//SECRET
check inv9 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o,inv9,inv9o]
} for 4

//SECRET
pred inv10o {
	all j : Junction, t : succs.j | some t.signals & Semaphore
}

//SECRET
check inv10 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o,inv10,inv10o]
} for 5

// Only this invariant is classified by the following commands:
pred ODD_student { inv5 }
pred ODD_oracle { inv5o }
pred ODD_context { (some ThisShouldBeRejected iff ((inv5) and not (inv5o))) and (no Signal and inv1o and inv2o and inv3o and inv4o) }
run ODD_feasible { ODD_context } for 4
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 4
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 4
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 4
