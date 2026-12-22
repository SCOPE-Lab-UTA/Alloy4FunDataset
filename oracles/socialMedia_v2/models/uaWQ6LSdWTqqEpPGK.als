// Submission uaWQ6LSdWTqqEpPGK; model socialMedia_v2; target inv8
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
	all x: Photo | one posts.x
}
 

pred inv2 {
	// Users cannot follow themselves.
  	all x: User | x not in x.follows
}


pred inv3 {
	// Users can see ads posted by everyone, 
	// but only see non ads posted by followed users.
  	all x: User, y: Photo | y in x.sees implies (y in Ad or (some z: User | y in z.posts and z in x.follows))

}


pred inv4 {
	// If a user posts an ad then all its posts should be labeled as ads. 
  	all x: User, y, z: Photo | y in x.posts and z in x.posts and y in Ad implies z in Ad
}


pred inv5 {
	// Influencers are followed by everyone else.
  	all x, y: User | x in Influencer and x not in y implies x in y.follows
}


pred inv6 {
	// Influencers post every day.
  	all d: Day, x: Influencer | some p: Photo | x->p in posts and p->d in date
}


pred inv7 {
	// Suggested are other users followed by followed users, but not yet followed.
	all s, x: User | s in x.suggested iff (some y: User | y in x.follows and s in y.follows and s not in x.follows and s not in x)
}


pred inv8 {
	// A user only sees ads from followed or suggested users.
  	all x: User, p: Ad | p in x.sees implies (some y: User | (y in x.follows or y in x.suggested) and p in y.posts)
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
