/-!
# The level-59 count, the kernel run

`C59.countA` counts the leaves of the pruned level-59 search (the search of `KillSearch.enumA`)
without building them, and `C59.countA_run` evaluates `C59.countA C59.pool 20 0 = 49961` in the
kernel. The module imports nothing (the data `pool`, `Mscale`, `thrM`, `wt`, `wsum` are verbatim
copies of those of `Sixty.lean`), so that the kernel run fits the memory cap; `Count59.lean` proves
the copies equal to the originals and gives the run its meaning (`countA_eq`, `count59`).

Paper: Corollary `cor:count59` (the kernel run).
-/

namespace Erdos307.C59

def pool : List Nat :=
  [173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
   569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
   769, 773, 787]


def Mscale : Nat := 587711349675320102989400444802724115225082390560315736634930041277275195793926797047357491327110462658195324486047607003645301092965092456412595768353430843365413065818682917883304285583082671336687009563216918389800112386407484406460630913698814543629186115898642231481641279546576957597435648091657212688633258316137955056230

def thrM : Nat := 51939544712372837647132640693577364405383408682167116022881026223508385622321458625953051757761670930410762435263904996223412245192936938377507142658269568299072467675482885770362996356391496756103183827391682873428828074408124338251716757174763359832316200290202236585011125358070640802967809934728716326824038096278558994409

def wt (x : Nat) : Nat := Mscale / x

def wsum (l : List Nat) : Nat := (l.map wt).sum

/-- The number of leaves of the pruned search, without building them. -/
def countA : List Nat → Nat → Nat → Nat
  | _, 0, cur => if thrM ≤ cur then 1 else 0
  | [], _ + 1, _ => 0
  | x :: xs, need + 1, cur =>
    if cur + wsum ((x :: xs).take (need + 1)) < thrM then 0
    else countA xs need (cur + wt x) + countA xs (need + 1) cur

/-- The kernel run: `49,961`. -/
theorem countA_run : countA pool 20 0 = 49961 := by decide +kernel

end Erdos307.C59
