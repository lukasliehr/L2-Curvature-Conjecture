import Curvature.Optical.Massive.EnergySpace.Intrinsic

/-!
# Component equivalence, literal traces, and maps of fixed fibres

For `st:fm110-2:energy-space`, the constants depend on the
comparison parameter and the finite lists of slot counts. The
extension of a fibre map by the input projection has no extra
dimension factor.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Intrinsic

open Sharp (X time slab openSlab Cutoff)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class Hs axis Gradient testD HasWeakDeriv)
open Heat.Parameter (Time)

variable {s C₀ h η : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ] {p q : ι → ℕ} {a b : κ → ℕ}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : Leaves C₀ h η s E M} {hc : h + η ≤ (2*C₀)⁻¹}
    {R : (D.family hc).Bundle p q} {Q : (D.family hc).Bundle a b} {v : Base → Ambient p q}
    (u : Intrinsic D hc R v) (hR : constant (D.family hc) R)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

theorem classical (hv : ContinuousOn v (Strip s)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    ⇑(u.value t) =ᵐ[volume] fun x => v (t,x) :=
  u.timeValue.classical D.time.1 hv ht

include hR

theorem components :
    ∃ U : Components s v, u.dt =ᵐ[slab s] U.derivative ∧ EqOn u.value U.trace (Icc 0 s) ∧
      U.size ≤ ENNReal.ofReal (cost C₀ p q) * u.size ∧
      u.size ≤ ENNReal.ofReal (cost C₀ p q) * U.size := by
  let d := u.data hR
  obtain ⟨_,ht,hv,he⟩ := u.agrees d
  rw [he]
  exact ⟨d.components,ht,hv,d.lower,d.upper⟩

theorem euclidean : Sharp.Euclidean.energy s v ≤ ENNReal.ofReal (cost C₀ p q) * u.size :=
  (u.data hR).euclidean.trans_eq (congrArg (_ * ·) (u.agrees (u.data hR)).2.2.2.symm)

theorem derivative_fixed :
    (R (clock (D.family hc) 0)).P 0 ∘ u.dt =ᵐ[slab s] u.dt :=
  ((u.agrees (u.data hR)).2.1.fun_comp _).trans
    ((u.data hR).derivative_fixed.trans (u.agrees (u.data hR)).2.1.symm)

theorem trace_fixed (t : Time s) :
    ∀ᵐ x ∂volume, (R t).P x (u.value t x) = u.value t x := by
  rw [(u.agrees (u.data hR)).2.2.1 t.property]
  exact (u.data hR).trace_fixed t

theorem trace (C : Cutoff) :
    ∃ U : ℝ → Hs.realSpace (1/2) 2 (Ambient p q),
      ContinuousOn U (Icc 0 s) ∧
      (∀ t ∈ Icc 0 s, Hs.realPhysical (by norm_num) (U t) = u.value t) ∧
      (⨆ t ∈ Icc 0 s, ‖U t‖ₑ + eLpNorm (u.value t) 4 volume) ≤
          ENNReal.ofReal traceCost * ENNReal.ofReal (cost C₀ p q) * u.size := by
  obtain ⟨U,hu,_,ht⟩ := (u.data hR).trace C
  obtain ⟨_,_,hv,he⟩ := u.agrees (u.data hR)
  refine ⟨U,hu,fun t hm => (ht t hm).1.trans (hv hm).symm,iSup₂_le fun t hm => ?_⟩
  rw [hv hm,he]
  exact (ht t hm).2

theorem map (C : Cutoff) (A : Ambient p q →L[ℝ] Ambient a b)
    (hQ : constant (D.family hc) Q)
    (hA : ∀ x, (R (clock (D.family hc) 0)).P 0 x = x →
      (Q (clock (D.family hc) 0)).P 0 (A x) = A x) :
    ∃ y : Intrinsic D hc Q (A ∘ v),
      y.dt =ᵐ[slab s] A ∘ u.dt ∧
      (∀ t ∈ Icc 0 s, y.value t = A.compLpL 2 volume (u.value t)) ∧
      y.size ≤ ENNReal.ofReal (cost C₀ a b) * 20 * ENNReal.ofReal (cost C₀ p q) *
        ENNReal.ofReal ‖A‖ * u.size := by
  obtain ⟨d,hd,ht,he⟩ := (u.data hR).map C A hQ hA
  let y := read d
  obtain ⟨_,h₁,h₂,h₃⟩ := u.agrees (u.data hR)
  obtain ⟨_,g₁,g₂,g₃⟩ := y.agrees d
  refine ⟨y,g₁.trans (hd.trans (h₁.symm.fun_comp A)),fun t hm => ?_,?_⟩
  · rw [g₂ hm,h₂ hm,ht t hm]
  rwa [g₃,h₃]

omit hR

section Extension
variable {K : ℝ} {L : Leaf K} (P : Projection L p q) (S : Projection L a b)
    (A : P.fibre 0 →L[ℝ] S.fibre 0)

def extend : Ambient p q →L[ℝ] Ambient a b :=
  (S.fibre 0).subtypeL.comp (A.comp (P.project 0))

theorem extend_le : ‖extend P S A‖ ≤ ‖A‖ := by
  refine (extend P S A).opNorm_le_bound (norm_nonneg A) ?_
  intro x
  exact (A.le_opNorm (P.project 0 x)).trans
    (mul_le_mul_of_nonneg_left (P.norm_le 0 x) (norm_nonneg _))

theorem extend_fixed (x : Ambient p q) : S.P 0 (extend P S A x) = extend P S A x :=
  S.mem.mp (A (P.project 0 x)).property

theorem extend_apply (x : P.fibre 0) : extend P S A x.val = (A x).val := by
  change (A (P.project 0 x.val)).val = _
  rw [P.project_subtype]

end Extension
end Curvature.Optical.Massive.EnergySpace.Intrinsic
