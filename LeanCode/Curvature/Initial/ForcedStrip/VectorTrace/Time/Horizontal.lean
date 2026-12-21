import Curvature.Initial.ForcedStrip.VectorTrace.Time.Symbols

/-!
# Scalar products and sums in the graph Sobolev scale

For `st:initial-angular:vector-trace-prop`, use the compact-test
definition of each representative. Only finite right sides require
choosing the corresponding Sobolev classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Time
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (leafH size Horizontal Represents)
open LapseMultipliers (coefficientField plan scalarSlot plan_matrix)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s : ℝ} {f m : Ambient → ℝ} {b : ℝ}

theorem size_sum {ι : Type*} [Fintype ι] (z : ι → Plane → ℂ) :
    size b (fun y => ∑ i, z i y) ≤ ∑ i, size b (z i) := by
  by_cases h : (∑ i, size b (z i)) = ⊤
  · rw [h]; exact le_top
  have hh := ENNReal.sum_lt_top.mp (lt_top_iff_ne_top.mpr h)
  choose u hu using fun i => Norms.finite_iff.mp ((hh i (Finset.mem_univ _)).ne)
  have he := Represents.sum hu (fun _ => 1)
  simp only [one_mul,one_smul] at he
  simp_rw [he.size_eq,fun i => (hu i).size_eq]
  exact enorm_sum_le _ _

theorem size_sub (z t : Plane → ℂ) :
    size b (fun y => z y - t y) ≤ size b z + size b t := by
  by_cases hz : size b z = ⊤
  · rw [hz,top_add]; exact le_top
  by_cases ht : size b t = ⊤
  · rw [ht,add_top]; exact le_top
  obtain ⟨u,hu⟩ := Norms.finite_iff.mp hz
  obtain ⟨v,hv⟩ := Norms.finite_iff.mp ht
  have hp : ∀ i : Fin 2, Represents (![z,t] i) (![u,v] i) := by
    intro i
    fin_cases i
    · exact hu
    exact hv
  have he : Represents (fun y => z y - t y) (u-v) := by
    simpa [Fin.sum_univ_two,sub_eq_add_neg] using Represents.sum hp ![1,-1]
  rw [he.size_eq,hu.size_eq,hv.size_eq]
  exact enorm_sub_le

theorem product (h : Datum T CL ε g k F) (hs : s ∈ times 2)
    (hm : Regular (F.S w) m) (hf : Regular (F.S w) f)
    (hc : Leaf.coefficient g F w s (coefficientField m) < ⊤)
    (ht : leafH F w s (1/2) f < ⊤) :
    leafH F w s (1/2) (fun x => m x * f x) ≤ ENNReal.ofReal CL *
      Leaf.coefficient g F w s (coefficientField m) * leafH F w s (1/2) f := by
  obtain ⟨u,hu⟩ := Norms.finite_iff.mp ht.ne
  have hr : Leaf.SmoothRow F w s (coefficientField m) :=
    fun _ => Leaf.smooth_of_regular (hm.post Complex.ofRealCLM.contDiff) s
  obtain ⟨A⟩ := h.calculus.leaf.coefficient w s hs T.scalar T.scalar T.scalar
    plan (1/2) (by norm_num) _ hr hc
  let z := fun y => (F.pullScalar w f s y : ℂ)
  have hz : ContDiff ℝ ∞ z :=
    Complex.ofRealCLM.contDiff.comp (hf.smooth.comp_contDiff (F.chart w hs).1
      (fun _ => F.mem w ⟨hs,trivial⟩))
  have he (y) : plan.product (g (F.X w (s,y))) (fun i => coefficientField m i (F.X w (s,y)))
      (fun _ => z y) scalarSlot = (F.pullScalar w (fun x => m x * f x) s y : ℂ) := by
    rw [Leaf.Layout.Plan.product,Fintype.sum_subsingleton _ scalarSlot]
    refine (congrArg (· * z y) (plan_matrix g F w s m scalarSlot scalarSlot y)).trans ?_
    exact (Complex.ofReal_mul ..).symm
  have hh := A.smooth_estimate (z := fun _ => z) (Z := fun _ => u) ⟨fun _ => hz,fun _ => hu⟩
  simp only [Fintype.sum_subsingleton _ scalarSlot,he] at hh
  exact hh

end Curvature.Initial.ForcedStrip.VectorTrace.Time
