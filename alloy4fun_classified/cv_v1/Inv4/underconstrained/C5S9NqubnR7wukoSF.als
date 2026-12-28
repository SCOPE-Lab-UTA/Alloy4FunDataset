/* 
    Consider the following model of an online CV platform that allows a
    profile to be updated not only by its owner but also by external institutions,
    to certify that the user indeed has produced certain works. 
    Works must have some unique global identifiers, that are used to
    clarify if two works are in fact the same.
*/

abstract sig Source {}
sig User extends Source {
    profile : set Work,
    visible : set Work
}
sig Institution extends Source {}

sig Id {}
sig Work {
    ids : some Id,
    source : one Source
}

// Specify the following invariants!
// You can check their correctness with the different commands and
// specifying a given invariant you can assume the others to be true.

pred Inv1 { // The works publicly visible in a curriculum must be part of its profile
all u:User| u.visible in u.profile
}


pred Inv2 { // A user profile can only have works added by himself or some external institution
all disj u,u2:User| all w:Work| w in u.profile implies u2 not in w.source  
}


pred Inv3 { // The works added to a profile by a given source cannot have common identifiers
all disj w1,w2:Work|all u:User| w1 in u.profile and w2 in u.profile implies
                                                     w1.source!=none and                                                                         w2.source!=none and
                                                                  #(w1.ids & w2.ids)<1
}


pred Inv4 { // The profile of a user cannot have two visible versions of the same work
all u:User|all disj w1,w2:Work| w1 in u.visible and w2 in u.visible implies
                                                                   w1.ids!=w2.ids
}

//SECRET
pred Inv1o {
	all u : User | u.visible in u.profile
}

//SECRET
pred Inv2o {
	all u : User | u.profile.source in Institution+u
}

//SECRET
pred Inv3o {
	all u : User, disj x,y : u.profile | x.source = y.source implies no (x.ids & y.ids)
}

//SECRET
pred Inv4o {
	all u : User, disj x,y : u.visible | x not in y.^(ids.~ids)
}

// --- Output Directed Debugging (ODD) Comparisons ---
pred ODD_student { Inv4 }
pred ODD_oracle { Inv4o }
pred ODD_context { Inv1o and Inv2o and Inv3o }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
