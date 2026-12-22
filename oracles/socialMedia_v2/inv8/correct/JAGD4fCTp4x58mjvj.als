// Submission JAGD4fCTp4x58mjvj; model socialMedia_v2; target inv8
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
  all p : Photo | one  u : User | p in u.posts
 // Every image is posted by one user.
}
 

pred inv2 {
  no u : User | u in u.follows
	// Users cannot follow themselves.
}


pred inv3 {
  all u : User, p : Photo | 
    (p in Ad or (p in u.sees implies some u1 : User | p in u1.posts and u1 in   	u.follows))
	// Users can see ads posted by everyone, 
	// but only see non ads posted by followed users.
}


pred inv4 {
  all u : User | 
    (some p : Photo | p in Ad and p in u.posts) implies 
    all p1 : Photo | p1 in u.posts implies p1 in Ad
	// If a user posts an ad then all its posts should be labeled as ads. 

}


pred inv5 {
   all i : Influencer | all u : User -i | i in u.follows
	// Influencers are followed by everyone else.
}


pred inv6 {
  all d : Day, i : Influencer| some p : Photo | p in i.posts and p.date= d
	// Influencers post every day.

}


pred inv7 {
 	all u, s : User | s!=u and (s in u.suggested implies s in u.follows.follows     and s not in u.follows)

	// Suggested are other users followed by followed users, but not yet followed.
	
}


pred inv8 {
  all u : User, a : Photo | 
    a in Ad and a in u.sees implies 
    (some u1 : User | u1 in u.follows and a in u1.posts) or 
    (some u2 : User | u2 in u.suggested and a in u2.posts)
	// A user only sees ads from followed or suggested users.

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
