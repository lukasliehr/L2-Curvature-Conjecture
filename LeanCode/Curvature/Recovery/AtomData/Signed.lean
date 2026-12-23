import Curvature.Recovery.AtomData.Faces

/-!
# Signed derivative data of a pullback

For Lemma `st:fd179-1:atoms`. The coordinates `(t,x)` carry the measure `dV` of the wave product to
the volume of the slab, and the phases, their spatial frame derivatives and the clock agree. The
signed derivative data of the pullback of a function are therefore signed derivative data of the
function, with the same labels, signs, births, profiles, representatives and budget.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.AtomData

open Angular (Space Sphere)
open Connection (Setting)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open ProductSlab (Window)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]

/-- The measure `dV` of a window is the volume of the slab over its times. -/
theorem volume_map {Q : ProductSlab.Framed S} (h : SameProduct Q P) (W : Window S) :
    (Q.vol W).map (place P W) =
      (P.slab.slabVolume P.long).restrict (t ⁻¹' Icc W.a W.b) := by
  have hc := (place_embedding P W).continuous.measurable
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  refine (lintegral_map hF hc).trans ((Q.lintegral_vol W (hF.comp hc)).trans ?_)
  refine Eq.trans (lintegral_congr fun r => ?_)
    (P.slab.lintegral_slabVolume P.long (cutOf P W) hF).symm
  rw [leaf_measure h W r]
  refine lintegral_congr fun x => ?_
  have hn : Q.n W (r,x) = lapse I g t (P.leaf (timeOf P W r) x) :=
    (congrFun (h.window W).lapse_map (r,x)).trans (congrArg (lapse I g t) (place_leaf P W r x))
  rw [hn,Function.comp_apply,place_leaf P W r x]
  rfl

section Transfer

variable {D : ProductSlab.Data S} (hD : SameProduct D.toFramed P) {Φ : FaceFamily I g t}
  (hu : ∀ σ θ q, D.u σ θ q = Φ.u σ (place P D.full q,θ))
  {Ψ : SignedPhases A (D.metric D.full) (cutClock D.full.J)}
  (hΨ : ∀ σ θ q, Ψ.u σ (q,θ) = D.phi D.full σ θ q) {f : M → ℝ} (hf : SmoothScalar I f)
include hD hu hΨ

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The integrands of the labels agree. -/
theorem integrand_map {J : Set ℝ} {L : Labels J} (sign : L.Γ → Sign) (birth : L.Γ → ℝ)
    (G : L.Γ × (Sphere × ℝ) → ℂ) (i : Fin 3) (q : D.full.J × Space) :
    Ψ.integrand sign birth G q ((D.setting D.full).e i.succ q) =
      Φ.integrand sign birth G (place P D.full q) (C.e i.succ (place P D.full q)) := by
  funext z
  have hv : Ψ.u (sign z.1) (q,z.2) = Φ.u (sign z.1) (place P D.full q,z.2) :=
    (hΨ _ _ q).trans (hu _ _ q)
  have hp : (fun q => Ψ.u (sign z.1) (q,z.2)) =
      (fun p => Φ.u (sign z.1) (p,z.2)) ∘ place P D.full :=
    funext fun q => (hΨ _ _ q).trans (hu _ _ q)
  have hs : SmoothScalar I fun p => Φ.u (sign z.1) (p,z.2) :=
    (Φ.signed (P.slab.temporal P.long) C.clock (sign z.1) z.2).smooth_u
  have h₁ : Ψ.component (sign z.1) q z.2 ((D.setting D.full).e i.succ q) =
      Φ.component (sign z.1) (place P D.full q) z.2 (C.e i.succ (place P D.full q)) := by
    rw [Ψ.component_eq (D.slab D.full) (sign z.1) z.2 ((D.setting D.full).e_clock i q),
      Φ.component_eq (P.slab.temporal P.long) (sign z.1) z.2 (C.e_clock i _),hp]
    exact congrFun ((hD.window D.full).d_map hs q) i
  rw [SignedPhases.integrand,SignedPhases.integrand,h₁,hv,place_clock P D.full q]
  rfl

include hf in
/-- Signed derivative data of a pullback as signed derivative data of the function. -/
def transfer (K : ClosedCut P.J) (Q : SignedData Ψ (D.vol D.full)
    (fun i q => (D.setting D.full).e i.succ q) (Icc 0 S) (Icc K.left K.right)
      (f ∘ place P D.full)) :
    SignedData Φ.toSignedPhases (P.slab.slabVolume P.long) (fun a p => C.e a.succ p) P.J.carrier
      (Icc K.left K.right) f where
  smooth := hf
  labels := Q.labels
  sign := Q.sign
  birth := Q.birth
  measurable_sign := Q.measurable_sign
  measurable_birth := Q.measurable_birth
  birth_mem := Q.birth_mem
  f := Q.f
  strong := Q.strong
  finite := Q.finite
  G := Q.G
  measurable_G := Q.measurable_G
  represents := Q.represents
  identity := by
    have hr : range (place P D.full) = univ :=
      eq_univ_of_forall fun p => place_onto P D.full (P.slab.values P.long p)
    have e : MeasurableEmbedding (place P D.full) :=
      (place_embedding P D.full).measurableEmbedding (hr ▸ .univ)
    have hv : (D.vol D.full).map (place P D.full) = P.slab.slabVolume P.long :=
      (volume_map hD D.full).trans (Measure.restrict_eq_self_of_ae_mem
        (.of_forall fun p => P.slab.values P.long p))
    have hm : (P.slab.slabVolume P.long).restrict (t ⁻¹' Icc K.left K.right) =
        ((D.vol D.full).restrict (cutClock D.full.J ⁻¹' Icc K.left K.right)).map
          (place P D.full) := by
      rw [← hv,e.restrict_map]
      refine congrArg (fun s => ((D.vol D.full).restrict s).map (place P D.full))
        (Set.ext fun q => ?_)
      rw [mem_preimage,mem_preimage,place_clock P D.full q]
      rfl
    rw [hm]
    refine e.ae_map_iff.mpr (Q.identity.mono fun q hq a => ?_)
    have h₁ := integrand_map hD hu hΨ Q.sign Q.birth Q.G a q
    have h₂ : mvfderiv A (f ∘ place P D.full) q ((D.setting D.full).e a.succ q) =
        mvfderiv I f (place P D.full q) (C.e a.succ (place P D.full q)) :=
      congrFun ((hD.window D.full).d_map hf q) a
    have h₃ := hq a
    rw [h₁,h₂] at h₃
    exact h₃

/-- The transport keeps the labels, the signs, the births, the profiles and the budget. -/
theorem transfer_fields (K : ClosedCut P.J) (Q : SignedData Ψ (D.vol D.full)
    (fun i q => (D.setting D.full).e i.succ q) (Icc 0 S) (Icc K.left K.right)
      (f ∘ place P D.full)) :
    (transfer hD hu hΨ hf K Q).labels = Q.labels ∧
      HEq (transfer hD hu hΨ hf K Q).sign Q.sign ∧ HEq (transfer hD hu hΨ hf K Q).birth Q.birth ∧
      HEq (transfer hD hu hΨ hf K Q).f Q.f ∧ HEq (transfer hD hu hΨ hf K Q).G Q.G ∧
      (transfer hD hu hΨ hf K Q).budget = Q.budget :=
  ⟨rfl,.rfl,.rfl,.rfl,.rfl,rfl⟩

end Transfer

end Curvature.Recovery.AtomData
