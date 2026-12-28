/* 
Each node as a set of outgoing edges, representing a directed graph without multiple edged.
*/
sig Node {
	adj : set Node
}

/*
The graph is undirected, ie, edges are symmetric.
http://mathworld.wolfram.com/UndirectedGraph.html
*/
pred undirected {
 	adj in ~adj 
}

/*
The graph is oriented, ie, contains no symmetric edges.
http://mathworld.wolfram.com/OrientedGraph.html
*/
pred oriented {
	all e1, e2 : Node | e1 -> e2 in adj implies e2 -> e1 not in adj
  
}

/*
The graph is acyclic, ie, contains no directed cycles.
http://mathworld.wolfram.com/AcyclicDigraph.html
*/
pred acyclic {
	all e1 : Node | e1 not in e1.^adj
}

/*
The graph is complete, ie, every node is connected to every other node.
http://mathworld.wolfram.com/CompleteDigraph.html
*/
pred complete {
	adj = Node -> Node
}

/*
The graph contains no loops, ie, nodes have no transitions to themselves.
http://mathworld.wolfram.com/GraphLoop.html
*/
pred noLoops {
	all e1 : Node | e1 not in e1.adj
}

/*
The graph is weakly connected, ie, it is possible to reach every node from every node ignoring edge direction.
http://mathworld.wolfram.com/WeaklyConnectedDigraph.html
*/
pred weaklyConnected {
	all e1 : Node | Node in (e1.*adj + ^adj.e1)
}

/*
The graph is strongly connected, ie, it is possible to reach every node from every node considering edge direction.
http://mathworld.wolfram.com/StronglyConnectedDigraph.html
*/
pred stonglyConnected {
	all e1 : Node | Node in (e1.*adj)
}

/*
The graph is transitive, ie, if two nodes are connected through a third node, they also are connected directly.
http://mathworld.wolfram.com/TransitiveDigraph.html
*/
pred transitive {
	all e1, e3 : Node | some e2 : Node | (e1 -> e2 in adj and e2 -> e3 in adj) implies e1 -> e2 in adj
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
pred ODD_student { transitive }
pred ODD_oracle { transitiveO }
pred ODD_context { }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
