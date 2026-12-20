import Curvature.Optical.Initial.Evaluation

/-!
# Evolution of parameter derivatives

Differentiate the integral identity in the initial data first. Integration
and constant-path extension are bounded linear operators. Evaluation at
a fixed tuple and the fundamental theorem of calculus give the within-time
derivative. The finite-dimensional reconstruction lemma then promotes
these identities to the operator norm.
-/

open Filter Set Function
open scoped ContDiff Topology
open Curvature.Parabolic Curvature.CurveIntegral

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {U : Set (ℝ × E)} {k : ℕ∞} {V : ℝ × E → E} {W : Set E}
    {q : Icc a b} {Z B : E → Path a b E}

namespace PathFamily

variable [CompleteSpace E]

def realize (hab : a ≤ b) (Z : E → Path a b E) (p : ℝ × E) : E :=
  extend hab (Z p.2) p.1

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp] theorem realize_apply (hab : a ≤ b) (x : E) (t : Icc a b) :
    realize hab Z (t, x) = Z x t := extend_coe hab _ t

theorem solution (h : PathFamily k U V q W Z B) (hab : a ≤ b) {x : E} (hx : x ∈ W) :
    Solution U V (Icc a b) (fun t => realize hab Z (t, x)) where
  nonempty := ⟨q, q.property⟩
  interval := ordConnected_Icc
  cont := (continuous_extend hab (Z x)).continuousOn
  graph t ht := by
    rw [show realize hab Z (t, x) = Z x ⟨t, ht⟩ from realize_apply hab x ⟨t, ht⟩]
    exact h.graph x hx ⟨t, ht⟩
  deriv _ t ht := by
    let s : Icc a b := ⟨t, ht⟩
    rw [show realize hab Z (t, x) = Z x s from realize_apply hab x s, ← h.field x hx s]
    change HasDerivWithinAt (extend hab (Z x)) (B x s) _ _
    rw [h.integral x hx]
    exact (primitive_hasDerivWithinAt hab q (B x) s).const_add x

theorem initial (h : PathFamily k U V q W Z B) (hab : a ≤ b) {x : E} (hx : x ∈ W) :
    realize hab Z (q, x) = x := by
  rw [realize_apply, h.integral x hx, ContinuousMap.add_apply, primitive_apply,
    CurveIntegral.integral_same, add_zero]
  rfl

theorem initial_spatial (h : PathFamily k U V q W Z B) (hab : a ≤ b)
    (ho : IsOpen W) {x : E} (hx : x ∈ W) :
    spatialDeriv (realize hab Z) (q, x) = ContinuousLinearMap.id ℝ E := by
  have he : (fun y => realize hab Z (q, y)) =ᶠ[𝓝 x] id :=
    (ho.eventually_mem hx).mono fun _ hy => h.initial hab hy
  exact he.fderiv_eq.trans fderiv_id

theorem velocity_eval (h : PathFamily k U V q W Z B) (hab : a ≤ b) :
    ∀ x ∈ W, ∀ t : Icc a b, B x t = V (t, realize hab Z (t, x)) := by
  intro x hx t
  rw [realize_apply, h.field x hx]

theorem jet_path (h : PathFamily k U V q W Z B) (hab : a ≤ b) (ho : IsOpen W)
    (j : ℕ) (hj : (j : ℕ∞) ≤ k) {x : E} (hx : x ∈ W) (v : Fin j → E) :
    iteratedFDeriv ℝ j Z x v =
      constantPath a b (iteratedFDeriv ℝ j (id : E → E) x v) +
      primitive hab q (iteratedFDeriv ℝ j B x v) := by
  let L : E →L[ℝ] Path a b E := constantPath a b
  let I : Path a b E →L[ℝ] Path a b E := primitive hab q
  have he : Z =ᶠ[𝓝 x] (L ∘ id) + (I ∘ B) :=
    (ho.eventually_mem hx).mono fun _ hy => h.integral _ hy
  have hd : ContDiffAt ℝ j B x :=
    (h.velocity.contDiffAt (ho.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hc : ContDiffAt ℝ j (id : E → E) x := contDiffAt_id
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_add_apply
    (L.contDiff.contDiffAt.comp x hc) (I.contDiff.contDiffAt.comp x hd),
    L.iteratedFDeriv_comp_left hc (i := j) le_rfl, I.iteratedFDeriv_comp_left hd (i := j) le_rfl]
  rfl

end PathFamily

variable [FiniteDimensional ℝ E]

theorem PathFamily.time_jet (h : PathFamily k U V q W Z B) (hab : a ≤ b) (ho : IsOpen W)
    (j : ℕ) (hj : (j : ℕ∞) ≤ k) (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ W) :
    HasDerivWithinAt (fun s => spatialJet j (PathFamily.realize hab Z) (s, x))
      (spatialJet j (fun p => V (p.1, PathFamily.realize hab Z p)) (t, x)) (Icc a b) t := by
  apply hasDerivWithinAt_jet_of_evaluations
  intro v
  let s : Icc a b := ⟨t, ht⟩
  have he : ∀ x ∈ W, ∀ t : Icc a b, Z x t = PathFamily.realize hab Z (t, x) :=
    fun x _ t => (PathFamily.realize_apply hab x t).symm
  have ht' := evaluated_jet ho h.velocity
    (z := fun p => V (p.1, PathFamily.realize hab Z p)) (h.velocity_eval hab) j hj s hx v
  let Y := iteratedFDeriv ℝ j B x v
  let y := iteratedFDeriv ℝ j (id : E → E) x v
  have hd : HasDerivWithinAt (fun r => y + extend hab (primitive hab q Y) r)
      (Y s) (Icc a b) t := (primitive_hasDerivWithinAt hab q Y s).const_add y
  rw [show spatialJet j (fun p => V (p.1, PathFamily.realize hab Z p)) (t, x) v = Y s from ht']
  refine hd.congr_of_mem ?_ ht
  intro r hr
  let u : Icc a b := ⟨r, hr⟩
  exact (evaluated_jet ho h.state he j hj u hx v).trans
    ((congrArg (fun c => c u) (h.jet_path hab ho j hj hx v)).trans
      (congrArg (y + ·) (extend_coe hab (primitive hab q Y) u).symm))

theorem PathFamily.time_spatial (h : PathFamily k U V q W Z B) (hab : a ≤ b) (ho : IsOpen W)
    (hV : SpatialRegular k U V) (hk : 1 ≤ k)
    (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ W) :
    HasDerivWithinAt (fun s => spatialDeriv (PathFamily.realize hab Z) (s, x))
      ((spatialDeriv V (t, PathFamily.realize hab Z (t, x))).comp
        (spatialDeriv (PathFamily.realize hab Z) (t, x))) (Icc a b) t := by
  let z := PathFamily.realize hab Z
  let L := (continuousMultilinearCurryFin1 ℝ E E).toContinuousLinearEquiv.toContinuousLinearMap
  have he (f : ℝ × E → E) (p : ℝ × E) : L (spatialJet 1 f p) = spatialDeriv f p := by
    ext v
    simp [L, spatialJet, spatialDeriv]
  have hz : SpatialRegular k (Icc a b ×ˢ W) z :=
    spatialRegular_of_paths hab ho h.state (fun y _ s => (PathFamily.realize_apply hab y s).symm)
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (h.time_jet hab ho 1 (by simpa using hk) t ht x hx)
  simp only [Function.comp_def, he] at hd
  have h₁ : HasFDerivAt (fun y => V (t, y)) (spatialDeriv V (t, z (t, x))) (z (t, x)) :=
    hV.hasFDerivAt hk (t, z (t, x)) ((h.solution hab hx).graph t ht)
  have h₂ : HasFDerivAt (fun y => z (t, y)) (spatialDeriv z (t, x)) x :=
    hz.hasFDerivAt hk (t, x) ⟨ht, hx⟩
  have h₃ := HasFDerivAt.comp (f := fun y => z (t,y)) (g := fun y => V (t,y)) x h₁ h₂
  have hcomp : spatialDeriv (fun p => V (p.1, z p)) (t, x) =
      (spatialDeriv V (t, z (t, x))).comp (spatialDeriv z (t, x)) :=
    h₃.fderiv
  rw [hcomp] at hd
  exact hd

end Curvature.Optical
