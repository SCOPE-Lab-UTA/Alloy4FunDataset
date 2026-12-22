// Submission nJyivkyocvED3t6to; model socialMedia_v2; target inv1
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
	all x : Photo | some y : User | x in y.posts
}
 

pred inv2 {
	// Users cannot follow themselves.
  	all x : User | not x in x.follows

}


pred inv3 {
	// Users can see ads posted by everyone, 
	 all u1 : User, p : Ad | p in u1.sees
    
    
    all u1 : User, p : Photo | 
        p not in Ad implies 
        (some u2 : User | u2 in u1.follows and p in u2.posts) implies p in u1.sees
  	

}


pred inv4 {
	// If a user posts an ad then all its posts should be labeled as ads. 
	all x : User | (some a : Ad | a in x.posts) => all p : x.posts | p in Ad
  
}


pred inv5 {
	// Influencers are followed by everyone else.

  all i : Influencer | all x : User | (x != i) => i in x.follows
}


pred inv6 {
  // Influencers post every day.
  all i : Influencer | all d : Day | some p : Photo | p in i.posts and p.date = d
}



pred inv7 {
	// Suggested are other users followed by followed users, but not yet followed.
   all u1 : User | all u2 : User | 
    (some u3 : User | (u3 in u1.follows and u2 in u3.follows and not u2 in u1.follows)) 
    implies u2 in u1.suggested
}


pred inv8 {
	// A user only sees ads from followed or suggested users.
  all u1 : User, p : Photo |
        p in u1.sees implies (some u2 : User | 
            (u2 in u1.follows or u2 in u1.suggested) and 
            u2 in p.posts and p in Ad)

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
pred ODD_student { inv1 }
pred ODD_oracle { inv1o }
pred ODD_context { (some ThisShouldBeRejected iff ((inv1) and not (inv1o))) and (no follows+sees+suggested) }
run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
