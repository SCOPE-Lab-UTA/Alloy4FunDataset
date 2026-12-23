// Submission PH4ExkT6iJvkkp2HX; model trainStation_v3; target inv10
// Original bounds: for 5.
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
    all s: Signal | one t: Track | s in t.signals
}


pred inv3 {
	// Exit tracks are those without successor
    all t: Track | (t in Exit implies t.succs = none) and (t.succs = none implies t in Exit)
}


pred inv4 {
	// Entry tracks are those without predecessors
    all t: Track | (t in Entry implies Track.succs - t = Track.succs) and (Track.succs - t = Track.succs implies t in Entry)
}


pred inv5 {
	// Junctions are the tracks with more than one predecessor
    all t: Track | (t in Junction implies (some t1, t2: Track | t1 != t2 and t in t1.succs and t in t2.succs)) and ((some t1, t2: Track | t1 != t2 and t in t1.succs and t in t2.succs) implies t in Junction)
}


pred inv6 {
	// Entry tracks must have a speed signal
    all t: Track | t in Entry implies (some s: Signal | s in t.signals and s in Speed)
}

pred inv7 {
	// The station has no cycles
    all t: Track | t not in t.^succs
}


pred inv8 {
	// It should be possible to reach every exit from every entry
    all en: Entry, ex: Exit | en = ex or ex in en.^succs
}


pred inv9 {
	// Tracks not followed by junctions do not have semaphores
    all t: Track | t.succs & Junction = none implies t.signals & Semaphore = none
}


pred inv10 {
	// Every track before a junction has a semaphore
    all t: Track | some t.succs & Junction implies some t.signals & Semaphore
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
pred ODD_student { inv10 }
pred ODD_oracle { inv10o }
pred ODD_context { (some ThisShouldBeRejected iff ((inv10) and not (inv10o))) and (inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o) }
run ODD_feasible { ODD_context } for 5
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 5
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 5
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 5
