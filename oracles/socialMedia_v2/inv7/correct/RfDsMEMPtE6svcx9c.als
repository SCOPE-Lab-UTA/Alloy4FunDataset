// Submission RfDsMEMPtE6svcx9c; model socialMedia_v2; target inv7
// Original bounds: for 4.
// The exact original comparison context, including feedback instrumentation, is preserved.
sig User {
    follows: set User,
    sees: set Photo,
    posts: set Photo,
    suggested: set User
}

sig Influencer extends User {}

sig Photo {
    date: one Day
}
sig Ad extends Photo {}

sig Day {}


pred inv1 {
    all p: Photo | one u: User | p in u.posts
}


pred inv2 {
    no u: User | u in u.follows
}


pred inv3 {
    all u: User, p: Photo |
        (p in u.posts and p not in Ad) implies (p in u.sees or p in u.follows.sees)
}


pred inv4 {
    all u: User | no p: Photo - u.posts - Ad | p in u.posts
}


pred inv5 {
    all u: User - Influencer | u in Influencer.follows
}


pred inv6 {
    all i: Influencer | all d: Day | some i.posts.date & d
}


pred inv7 {
    all u: User | u.suggested = (u.follows.follows - u.follows) - u
}


pred inv8 {
    all u: User, p: Photo |
        (p in Ad or (p in u.follows.posts or p in u.suggested.posts)) implies p in u.sees
}


run inv1 for 5
run inv2 for 5
run inv3 for 5
run inv4 for 5
run inv5 for 5
run inv6 for 5
run inv7 for 5
run inv8 for 5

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
	all p : Photo | one posts.p
}

//SECRET
check inv1 {
	verifypre[no follows+sees+suggested,inv1,inv1o]
} for 3 

//SECRET
pred inv2o {
	all p : User | p not in p.follows
}

//SECRET
check inv2 {
	verifypre[inv1o and no sees+suggested,inv2,inv2o]
} for 3

//SECRET
pred inv3o {
	all p : User | p.sees - Ad in p.follows.posts
}

//SECRET
check inv3 {
	verifypre[inv1o and inv2o and no suggested,inv3,inv3o]
} for 3

//SECRET
pred inv4o {
		all u : posts.Ad | u.posts in Ad
}

//SECRET
check inv4 {
	verifypre[inv1o and inv2o and inv3o and no suggested,inv4,inv4o]
} for 3

//SECRET
pred inv5o {
	all i : Influencer | follows.i = User - i
}

//SECRET
check inv5 {
	verifypre[inv1o and inv2o and inv3o and inv4o and no suggested,inv5,inv5o]
} for 3

//SECRET
pred inv6o {
	all i : Influencer, d : Day | some i.posts & date.d
}

//SECRET
check inv6 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and no suggested,inv6,inv6o]
} for 3

//SECRET
pred inv7o {
	all u : User | u.suggested = u.follows.follows - u.follows - u
}

//SECRET
check inv7 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and inv6o,inv7,inv7o]
} for 4

//SECRET
pred inv8o {
	all u : User, p : u.sees & Ad | p in u.(follows+suggested).posts	
}

//SECRET
check inv8 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o,inv8,inv8o]
} for 3

// Only this invariant is classified by the following commands:
pred ODD_student { inv7 }
pred ODD_oracle { inv7o }
pred ODD_context { (some ThisShouldBeRejected iff ((inv7) and not (inv7o))) and (inv1o and inv2o and inv3o and inv4o and inv5o and inv6o) }
run ODD_feasible { ODD_context } for 4
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 4
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 4
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 4
