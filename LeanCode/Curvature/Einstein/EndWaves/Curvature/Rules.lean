import Curvature.Einstein.EndWaves.Curvature.Jets

/-!
# Product and chain rules for uniform jet estimates

In Step 5 of `st:fe001-1:waves` the bounds are stable under fixed
bilinear operations, finite sums and composition of weight-zero
coefficients with a smooth map on the metric range.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

noncomputable section

namespace Curvature.Einstein.EndWaves.Ambient
open Iteration (openSlab isOpen_openSlab)
open Sobolev (axis)

variable {p n m k r : ℕ} {M : ℝ} {V W Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Sample p M → ℝ} {F G : Family p M V} {H : Family p M W}

theorem Jet.zero (Z : Sample p M → ℝ) (k r n : ℕ) :
    Jet Z k r n (fun _ _ => (0 : V)) := by
  induction k generalizing r n with
  | zero => exact of_zero (fun _ => contDiffOn_const) (Bound.zero _ _)
  | succ k ih =>
    refine of_step (fun _ => contDiffOn_const) (Bound.zero _ _) fun i t _ => ?_
    exact (ih (n := n+1) (r := t)).congr fun s z _ => by simp [δ]

theorem Jet.add (hf : Jet Z k r n F) (hg : Jet Z k r n G) :
    Jet Z k r n (fun s z => F s z + G s z) := by
  induction k generalizing r n F G with
  | zero => exact of_zero (fun s => (hf.smooth s).add (hg.smooth s)) (hf.base.add hg.base)
  | succ k ih =>
    refine of_step (fun s => (hf.smooth s).add (hg.smooth s)) (hf.base.add hg.base)
      fun i t ht => (ih (hf.step i ht) (hg.step i ht)).congr ?_
    intro s z hz
    rw [δ, fderiv_fun_add (hf.smooth.diff s hz) (hg.smooth.diff s hz)]
    rfl

theorem Jet.map (hf : Jet Z k r n F) (L : V →L[ℝ] W) :
    Jet Z k r n (fun s z => L (F s z)) := by
  induction k generalizing r n F with
  | zero => exact of_zero (hf.smooth.map L) (hf.base.map L)
  | succ k ih =>
    refine of_step (hf.smooth.map L) (hf.base.map L)
      fun i t ht => (ih (hf.step i ht)).congr ?_
    intro s z hz
    exact DFunLike.congr_fun (L.hasFDerivAt.comp z
      (hf.smooth.diff s hz).hasFDerivAt).fderiv (axis i)

theorem Jet.sub (hf : Jet Z k r n F) (hg : Jet Z k r n G) :
    Jet Z k r n (fun s z => F s z - G s z) := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.map (-ContinuousLinearMap.id ℝ V))

theorem Jet.sum {ι : Type*} (S : Finset ι) {A : ι → Family p M V}
    (h : ∀ i, Jet Z k r n (A i)) :
    Jet Z k r n (fun s z => ∑ i ∈ S, A i s z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (V := V) Z k r n)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Jet.bilinear (hf : Jet Z k r n F) (hh : Jet Z k r m H) (B : V →L[ℝ] W →L[ℝ] Y) :
    Jet Z k r (n+m) (fun s z => B (F s z) (H s z)) := by
  induction k generalizing n m r F H with
  | zero =>
    exact of_zero (fun s => Mixed.smooth_product B (hf.smooth s) (hh.smooth s))
      (hf.base.bilinear hh.base B)
  | succ k ih =>
    refine of_step (fun s => Mixed.smooth_product B (hf.smooth s) (hh.smooth s))
      (hf.base.bilinear hh.base B) fun i t ht => ?_
    have ht' : t ≤ r := by omega
    have hu := ih (hf.restrict (Nat.le_succ k) ht') (hh.step i ht)
    have hv := ih (hf.step i ht) (hh.restrict (Nat.le_succ k) ht')
    rw [show n+(m+1) = n+m+1 by omega] at hu
    rw [show n+1+m = n+m+1 by omega] at hv
    refine (hu.add hv).congr fun s z hz => ?_
    exact DFunLike.congr_fun (B.hasFDerivAt_of_bilinear (hf.smooth.diff s hz).hasFDerivAt
      (hh.smooth.diff s hz).hasFDerivAt).fderiv (axis i)

theorem Jet.apply {A : Family p M (V →L[ℝ] W)} (ha : Jet Z k r n A) (hf : Jet Z k r m F) :
    Jet Z k r (n+m) (fun s z => A s z (F s z)) :=
  ha.bilinear hf (ContinuousLinearMap.id ℝ _)

theorem Jet.comp {A : Family p M (W →L[ℝ] Y)} {B : Family p M (V →L[ℝ] W)}
    (ha : Jet Z k r n A) (hb : Jet Z k r m B) :
    Jet Z k r (n+m) (fun s z => (A s z).comp (B s z)) :=
  ha.bilinear hb (ContinuousLinearMap.compL ℝ V W Y)

theorem Jet.derivative (hf : Jet Z (k+1) (r+1) n F) :
    Jet Z k r (n+1) (fun s => fderiv ℝ (F s)) := by
  let L (i : Fin 4) := ContinuousLinearMap.smulRightL ℝ X V (EuclideanSpace.proj i)
  have he (i : Fin 4) : Jet Z k r (n+1) (fun s z => L i (δ i F s z)) :=
    (hf.step i (t := r) (by split <;> omega)).map (L i)
  refine (Jet.sum Finset.univ he).congr fun s z _ => ?_
  ext1 v
  rw [sum_apply]
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

section Coefficients

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Family p M E} {K D : Set E} {φ : E → W}

omit [NormedSpace ℝ W] [NormedSpace ℝ E] in
theorem Bound.coefficient (Z : Sample p M → ℝ) (hc : IsCompact K)
    (hv : ∀ s, MapsTo (A s) (openSlab s.T) K) (hφ : ContinuousOn φ K) :
    Bound Z 0 (fun s z => φ (A s z)) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hφ
  exact ⟨max C 0,le_max_right _ _,fun s => ⟨fun _ =>
    (hC _ (hv s s.mem)).trans (le_max_left _ _),fun h => False.elim (lt_irrefl _ h)⟩⟩

theorem Jet.coefficient (h : Jet Z k r 0 A) (hc : IsCompact K)
    (hv : ∀ s, MapsTo (A s) (openSlab s.T) K) (ho : IsOpen D) (hs : K ⊆ D)
    (hφ : ContDiffOn ℝ ∞ φ D) : Jet Z k r 0 (fun s z => φ (A s z)) := by
  have sm : Smooth (fun s z => φ (A s z)) :=
    fun s => hφ.comp (h.smooth s) ((hv s).mono_right hs)
  have b := Bound.coefficient Z hc hv (hφ.continuousOn.mono hs)
  induction k generalizing r W with
  | zero => exact of_zero sm b
  | succ k ih =>
    refine of_step sm b fun i t ht => ?_
    have ht' : t ≤ r := by omega
    have d := hφ.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
    have hd := ih (h.restrict (Nat.le_succ k) ht') d
      (fun s => d.comp (h.smooth s) ((hv s).mono_right hs))
      (Bound.coefficient Z hc hv (d.continuousOn.mono hs))
    refine (hd.apply (h.step i ht)).congr fun s z hz => ?_
    have h₁ := (hφ.contDiffAt (ho.mem_nhds (hs (hv s hz)))).differentiableAt (by simp)
    exact DFunLike.congr_fun (h₁.hasFDerivAt.comp z
      (h.smooth.diff s hz).hasFDerivAt).fderiv (axis i)

end Coefficients

end Curvature.Einstein.EndWaves.Ambient
