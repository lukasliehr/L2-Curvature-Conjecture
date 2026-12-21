import Curvature.Registration.Prefix.Commute.Propagate
import Curvature.Geometry.DifferentialBianchi
import Curvature.Bel.Vacuum

/-!
# Symmetries, the cyclic derivative and the two traced identities

For `jet:commute` and `jet:slot`, these identities hold with any ordered
prefix and any basis in a vacuum patch. The differential trace is zero
on the entire chart side, so its higher derivatives vanish there too.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Prefix.Commute

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {O : Set M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)


theorem four (e : Basis Slot ℝ (TangentSpace I p)) (a b c d : Slot) :
    entries hg e [a,b,c,d] = hg.four p (e a) (e b) (e c) (e d) := by
  have he : input e [a,b,c,d] 4 = ![e a,e b,e c,e d] := by
    funext j; fin_cases j <;> rfl
  change hg.jet 0 p (input e [a,b,c,d] 4) = _
  rw [he]
  rfl

theorem five (e : Basis Slot ℝ (TangentSpace I p)) (a b c d t : Slot) :
    entries hg e [a,b,c,d,t] = hg.jet 1 p ![e a,e b,e c,e d,e t] := by
  have he : input e [a,b,c,d,t] 5 = ![e a,e b,e c,e d,e t] := by
    funext j; fin_cases j <;> rfl
  change hg.jet 1 p (input e [a,b,c,d,t] 5) = _
  rw [he]

include hg in
omit [IsManifold I ∞ M] in
theorem inverse_symm (e : Basis Slot ℝ (TangentSpace I p)) : (inverse g e).IsSymm := by
  have h : (Cartan.gram g e).IsSymm := by
    ext i j
    exact hg.symm _ _ _
  exact h.inv

theorem zero_trace (hp : hg.ricciJet 0 p = 0) (e : Basis Slot ℝ (TangentSpace I p))
    (b d : Slot) :
    (∑ i, ∑ k, inverse g e i k * entries hg e [i,b,k,d]) = 0 := by
  obtain ⟨_,hP⟩ := hg.representative_spec p
  obtain ⟨L,hL⟩ := chartD_invertible I hP.source
  let c := e.map L.toLinearEquiv
  have hc (i) : c i = chartD I p p (e i) := DFunLike.congr_fun hL _
  have he : gram (hg.representative p (extChartAt I p p)) c = Cartan.gram g e := by
    ext i j
    rw [gram_apply,hc,hc,hP.eval hP.source hP.mem]
    rfl
  have hv : hg.ricciValue p (e b) (e d) = 0 := by rw [SmoothMetric.ricciValue,hp]; rfl
  rw [hg.ricciValue_eq,hP.metric.ricci_eq_sum hP.mem c,he] at hv
  simpa only [four,hg.four_eq,hc,inverse] using! hv

structure Vacuum (G : Metric) (X : Jet) : Prop where
  symmetric : G.IsSymm
  pairs : ∀ A, PairSymm (block X A)
  cycle : ∀ A a b c d, block X A a b c d + block X A b c a d + block X A c a b d = 0
  differential : ∀ A e a b c d,
    X (A ++ [e,a,b,c,d]) = X (A ++ [a,e,b,c,d]) - X (A ++ [b,e,a,c,d])
  ricci : ∀ A b d, (∑ μ, ∑ ν, G μ ν * X (A ++ [μ,b,ν,d])) = 0
  divergence : ∀ A b c d, (∑ μ, ∑ ν, G μ ν * X (A ++ [μ,ν,b,c,d])) = 0

include ha

theorem symmetries (ho : IsOpen O) (hp : p ∈ O) (e : Basis Slot ℝ (TangentSpace I p))
    (A : Word) : PairSymm (block (entries hg e) A) := by
  constructor
  · constructor
    · intro a b c d
      have hh := propagate_linear ha hg ho (F := fun _ X => X [a,b,c,d] + X [b,a,c,d])
        (fun _ _ _ _ _ h => (h _ le_rfl).add (h _ le_rfl))
        (fun q _ f => by dsimp only; rw [four,four,hg.four_swap_first,neg_add_cancel]) A p hp e
      exact eq_neg_of_add_eq_zero_left hh
    · intro a b c d
      have hh := propagate_linear ha hg ho (F := fun _ X => X [a,b,c,d] + X [a,b,d,c])
        (fun _ _ _ _ _ h => (h _ le_rfl).add (h _ le_rfl))
        (fun q _ f => by dsimp only; rw [four,four,hg.four_swap_last,neg_add_cancel]) A p hp e
      exact eq_neg_of_add_eq_zero_left hh
  · intro a b c d
    exact sub_eq_zero.mp (propagate_linear ha hg ho
      (F := fun _ X => X [a,b,c,d] - X [c,d,a,b])
      (fun _ _ _ _ _ h => (h _ le_rfl).sub (h _ le_rfl))
      (fun q _ f => by dsimp only; rw [four,four,hg.pair_symmetry,sub_self]) A p hp e)

theorem vacuum (ho : IsOpen O) (hv : hg.VacuumOn O) (hp : p ∈ O)
    (e : Basis Slot ℝ (TangentSpace I p)) : Vacuum (inverse g e) (entries hg e) := by
  refine ⟨inverse_symm hg e,symmetries ha hg ho hp e,?_,?_,?_,?_⟩
  · intro A a b c d
    refine propagate_linear ha hg ho (F := fun _ X =>
      X [a,b,c,d] + X [b,c,a,d] + X [c,a,b,d]) ?_ ?_ A p hp e
    · intro _ _ _ _ _ h
      exact ((h _ le_rfl).add (h _ le_rfl)).add (h _ le_rfl)
    · intro q _ f
      simp only [four]
      rw [hg.four_swap_last _ _ _ _,hg.four_swap_last (f b) (f c) _ _,
        hg.four_swap_last (f c) (f a) _ _,hg.lower_mixed,hg.lower_mixed,hg.lower_mixed,
        ← neg_add,← neg_add,← add_apply,← add_apply,← map_add,← map_add,
        hg.first_bianchi,map_zero,zero_apply,neg_zero]
  · intro A i a b c d
    apply sub_eq_zero.mp
    refine propagate_linear ha hg ho (F := fun _ X =>
      X [i,a,b,c,d] - (X [a,i,b,c,d] - X [b,i,a,c,d])) ?_ ?_ A p hp e
    · intro _ _ _ _ _ h
      exact (h _ (by simp)).sub ((h _ (by simp)).sub (h _ (by simp)))
    · intro q hq f
      have hh := hg.second_bianchi (f i) (f a) (f b) (f c) (f d)
      have hs := (symmetries ha hg ho hq f [a]).first b i c d
      simp only [block,List.cons_append,List.nil_append,five] at hs
      simp only [five]
      linarith only [hh,hs]
  · intro A b d
    refine propagate_linear ha hg ho (F := fun G X => ∑ μ, ∑ ν, G μ ν * X [μ,b,ν,d]) ?_
      (fun q hq f => zero_trace hg (hv q hq) f b d) A p hp e
    intro G x v Y D h
    exact Slope.sum (F := fun μ y => ∑ ν, G μ ν * Y y [μ,b,ν,d])
      fun μ => Slope.sum (F := fun ν y => G μ ν * Y y [μ,b,ν,d])
        fun ν => Slope.left _ (h [μ,b,ν,d] le_rfl)
  · intro A b c d
    refine propagate_linear ha hg ho (F := fun G X => ∑ μ, ∑ ν, G μ ν * X [μ,ν,b,c,d])
      ?_ ?_ A p hp e
    · intro G x v Y D h
      exact Slope.sum (F := fun μ y => ∑ ν, G μ ν * Y y [μ,ν,b,c,d])
        fun μ => Slope.sum (F := fun ν y => G μ ν * Y y [μ,ν,b,c,d])
          fun ν => Slope.left _ (h _ (by simp))
    · intro q hq f
      simp only [five]
      exact hg.vacuum_divergence ha ho hv hq f (f b) (f c) (f d)

end Curvature.Registration.Prefix.Commute
