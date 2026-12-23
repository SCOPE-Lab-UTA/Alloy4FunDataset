// Submission 9J4gZnft4FGPifGxm; model socialMedia_v2; target inv8
// Original bounds: for 3.
// The exact original comparison context, including feedback instrumentation, is preserved.
sig User {
	follows : set User,
	sees : set Photo,
	posts : set Photo,
	suggested : set User
}

sig Influencer extends User {}

sig Photo {
	date : one Day
}

sig Ad extends Photo {}

sig Day {}

pred inv1 {
	// Every image is posted by one user.
	all p : Photo | one u : User | u -> p in posts
}
 

pred inv2 {
	// Users cannot follow themselves.
	no u : User | u -> u in follows
}


pred inv3 {
	// Users can see ads posted by everyone, 
	// but only see non ads posted by followed users.
  	all u : User, p : Photo | (not p in Ad) and u -> p in sees implies u in follows.posts.p
}


pred inv4 {
	// If a user posts an ad then all its posts should be labeled as ads. 
	all a : Ad | all u : posts.a | all a2 : u.posts | a2 in Ad
}


pred inv5 {
	// Influencers are followed by everyone else.
	all i : Influencer | all u : User | i != u implies u -> i in follows
}


pred inv6 {
	// Influencers post every day.
	all d : Day, i : Influencer | some p : i.posts | p -> d in date
}


pred inv7 {
	// Suggested are other users followed by followed users, but not yet followed.
	all u : User | all u2 : suggested.u | not u -> u2 in follows and some u3 : User | u -> u3 in follows and u3 -> u2 in follows and u != u2 and u != u3 
}


pred inv8 {
	// A user only sees ads from followed or suggested users.
	all a : Ad, u : User | u -> a in sees implies all u2 : posts.a | u -> u2 in follows or u -> u2 in suggested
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
pred ODD_student { inv8 }
pred ODD_oracle { inv8o }
pred ODD_context { (some ThisShouldBeRejected iff ((inv8) and not (inv8o))) and (inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o) }
run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
