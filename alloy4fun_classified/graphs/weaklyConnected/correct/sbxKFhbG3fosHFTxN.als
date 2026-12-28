
sig Node {
	adj : set Node
}

/*
The graph is undirected, ie, edges are symmetric.
http://mathworld.wolfram.com/UndirectedGraph.html
*/
pred undirected {
	all disj n1,n2 : Node | n2 in n1.adj => n2 in adj.n1
}

/*
The graph is oriented, ie, contains no symmetric edges.
http://mathworld.wolfram.com/OrientedGraph.html
*/
pred oriented {
	all n : Node | n not in n.adj.adj
  	
  	no (iden & adj.adj)
}

/*
The graph is acyclic, ie, contains no directed cycles.
http://mathworld.wolfram.com/AcyclicDigraph.html
*/
pred acyclic {
	all n : Node | n not in n.^adj
  	
  	no (^adj & iden)
  	
  	iden - ^adj = iden
}

/*
The graph is complete, ie, every node is connected to every other node.
http://mathworld.wolfram.com/CompleteDigraph.html
*/
pred complete {
  	
	all n : Node | n.adj = Node
  	
  	all n1, n2 : Node | n2 in n1.adj
  	
    
  	all n : Node | n.adj = Node - n
}

/*
The graph contains no loops, ie, nodes have no transitions to themselves.
http://mathworld.wolfram.com/GraphLoop.html
*/
pred noLoops {
	no iden & adj
  	
	all n : Node | n not in n.adj
}

/*
The graph is weakly connected, ie, it is possible to reach every node from every node ignoring edge direction.
http://mathworld.wolfram.com/WeaklyConnectedDigraph.html
*/
fun undrAdj : Node -> Node {
 {n1 : Node, n2 : Node | n2 in n1.adj or n1 in n2.adj}
}
pred weaklyConnected {
	all disj n1, n2 : Node | n2 in n1.^undrAdj
}

/*
The graph is strongly connected, ie, it is possible to reach every node from every node considering edge direction.
http://mathworld.wolfram.com/StronglyConnectedDigraph.html
*/
pred stonglyConnected {
	all disj n1, n2 : Node | n2 in n1.^adj
}

/*
The graph is transitive, ie, if two nodes are connected through a third node, they also are connected directly.
http://mathworld.wolfram.com/TransitiveDigraph.html
*/
pred transitive {
	
  	all  a,b,c : Node | (a in adj.b and c in b.adj) => c in a.adj
    
  	all n1,n2 : Node | n2 in n1.adj.adj => n2 in n1.adj
    
  	all disj n1,n2 : Node | n2 in n1.adj.adj => n2 in n1.adj
}

//SECRET
pred undirectedO {
	adj = ~adj
}

//SECRET
pred orientedO {
	no adj & ~adj
}

//SECRET
pred acyclicO {
	all n : Node | n not in n.^adj
}

//SECRET
pred completeO {
	adj = Node -> Node
}

//SECRET
pred noLoopsO {
	no adj & iden
}

//SECRET
pred weaklyConnectedO {
	all n:Node | Node = n.*(adj+~adj)
}

//SECRET
pred stonglyConnectedO {
	all n:Node | Node = n.*adj
}

//SECRET
pred transitiveO {
	adj = ^adj
}

// --- Output Directed Debugging (ODD) Comparisons ---
pred ODD_student { weaklyConnected }
pred ODD_oracle { weaklyConnectedO }
pred ODD_context { }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
