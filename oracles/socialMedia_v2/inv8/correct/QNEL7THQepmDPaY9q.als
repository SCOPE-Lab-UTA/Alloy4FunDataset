// Submission QNEL7THQepmDPaY9q; model socialMedia_v2; target inv8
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
  
  
  
  all y : Photo | some x : User | x -> y in posts
  all x, z : User, y : Photo | x -> y in posts and z -> y in posts implies x = z
  
  
  all y : Photo | one x : User | x -> y in posts
  
  
  all y : Photo | one x : User | x in posts.y
  
  
  
  all y : Photo | one posts.y
  
}
 

pred inv2 {
  // Users cannot follow themselves.
  
  all p : User | not p -> p in follows
  
  
  no p : User | p -> p in follows
  
  
  
  no p : User | p in p.follows

}


pred inv3 {
  // Users can see ads posted by everyone, 
  // but only see non ads posted by followed users.
  
  all u : User, a : Photo | u -> a in sees implies a in Ad or
  	some u1 : User | u1 -> a in posts and u -> u1 in follows
  
  
  
  
  
  all u : User, a : Photo | u -> a in sees implies a in Ad or
  	some u1 : User | u1 in posts.a and u1 in u.follows
  
  
  
  
  	
  
  
  all u : User, a : Photo | u -> a in sees implies a in Ad or
  	some posts.a & u.follows
  
  
  
  
  
  
  
  
  all u : User, a : Photo | a in u.sees implies
  	 a in Ad or some posts.a & u.follows
  
  
  
  
  
  
  all u, u1 : User, a : Photo | u -> a in sees and not a in Ad
  	and u1 -> a in posts implies u -> u1 in follows
  
  
  
  
  
  all u, u1 : User |
  	(some a : Photo | u -> a in sees and not a in Ad and u1 -> a in posts)
	implies u -> u1 in follows

  

	
  
}


pred inv4 {
  // If a user posts an ad then all its posts should be labeled as ads.
  all u : User | some u.posts & Ad implies u.posts in Ad
}


pred inv5 {
  // Influencers are followed by everyone else.
  all u : User | 
  all i : Influencer | 
  	u != i implies i in u.follows
}


pred inv6 {
  // Influencers post every day.
  all i : Influencer | all d : Day | some p : i.posts | p.date = d

}


pred inv7 {
  // Suggested are other users followed by followed users, but not yet followed.
  all u : User | u.suggested = { s : User | some f : u.follows | s in 		f.follows and s not in u.follows and s != u }
}


pred inv8 {
  // A user only sees ads from followed or suggested users.
  all u : User | 
    all ad : u.sees & Ad | some poster : User | ad in poster.posts and (poster in u.follows or poster in u.suggested)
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
