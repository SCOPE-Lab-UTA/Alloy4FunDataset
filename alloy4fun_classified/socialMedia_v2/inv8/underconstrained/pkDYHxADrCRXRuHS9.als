// Submission pkDYHxADrCRXRuHS9; model socialMedia_v2; target inv8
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
// Specify the following properties.
// You can check their correctness with the different commands and
// when specifying each property you can assume all the previous ones to be true.

pred inv1 {
	// Every image is posted by one user.
	all p: Photo | one posts.p
}
 

pred inv2 {
	// Users cannot follow themselves.
	all u: User | u not in follows.u
}


pred inv3 {
	// Users can see ads posted by everyone, 
	// but only see non ads posted by followed users.
  	all disj u1: User, u2: User | (u1 in u2.follows) implies (u1.posts in u2.sees)
  	all u: User | all p: u.posts | (p not in Ad) implies (p not in u.sees)
  	
  	
  	
	
  	
  	
  	
  	
  	
  	
	
  	
  	
  	
  	
  	
}


pred inv4 {
	// If a user posts an ad then all its posts should be labeled as ads. 
  	all u: User | all disj p1: u.posts, p2: u.posts | (p1 in Ad) implies (p2 in Ad)
	
}


pred inv5 {
	// Influencers are followed by everyone else.
	all disj i: Influencer, u: User | i in u.follows
}


pred inv6 {
	// Influencers post every day.
	all d: Day | some i: Influencer | i.posts.date in d
}


pred inv7 {
	// Suggested are other users followed by followed users, but not yet followed.
	all disj u1: User, u2: User | all u3: u2.follows | ((u2 in u1.follows) and (u3 not in u1.follows)) implies u3 in u1.suggested
  	all u: User | u not in u.suggested
}	


pred inv8 {
	// A user only sees ads from followed or suggested users.
	all u: User, s: u.sees | all u1: u.follows, u2: u.suggested | (s in u1.posts) or (s in u2.posts)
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
