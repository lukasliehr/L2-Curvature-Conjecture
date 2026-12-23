import Curvature.Strategy.PrefixInputs.Restriction
import Curvature.Strategy.Provisional.Tails.Record
import Curvature.Strategy.Provisional.AngularCharts

/-!
# The reflected pair of branches

For `st:fd152-4:prefix-inputs`. The normalized phases `v_+(t,x,ω)` and `v_-(t,x,-ω)` have the same
seed and so they agree on the slab. Their normals and flows agree, and in one projection basis so
do the transported graph charts. A basis which is positive for `(+,ω)` is positive for `(-,-ω)`,
which gives qualitative records with common bases for all reflected pairs.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt planeAt_eq)
open Optical.NormalData (plus minus)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (AngularBasis)
open Parabolic (spatialDeriv)

variable {S Λ K : ℝ} {T : TransportedDatum S}

/-- At time zero `v_+(0,x,ω) = v_-(0,x,-ω)`. -/
def Reflected (T : TransportedDatum S) : Prop :=
  ∀ (x : Space) (θ : Sphere), T.v plus (0,x) θ = T.v minus (0,x) (-θ)

namespace Reflected
variable (hT : Reflected T) (h : UniformDatum T Λ)
include hT h

/-- **The reflected phases agree.** -/
theorem phase {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    T.v plus (t,x) θ = T.v minus (t,x) (-θ) := by
  have h₁ : NormalizedPhase.Phase (h.buffer minus).product
      fun q => T.v minus (q.1,q.2.1) q.2.2 := by
    rw [← h.buffer_neg minus]
    exact (h.buffer minus).neg_phase
  have h₂ : NormalizedPhase.Phase (h.buffer minus).product
      fun q => T.v plus (q.1,q.2.1) q.2.2 := by
    rw [← h.buffer_neg plus]
    exact (h.buffer plus).neg_phase
  exact NormalizedPhase.uniqueness_antipodal h₁ h₂ (a₀ := fun q => T.v minus (0,q.1) q.2)
    (fun _ _ => rfl) (fun x θ => hT x θ) t ht x θ

variable {p : Event} (hp : p.1 ∈ Icc 0 S) (θ : Sphere)

include hp in
theorem momentum : T.momentum plus p θ = T.momentum minus p (-θ) :=
  congrArg (fun f : Space → ℝ => fderiv ℝ f p.2) (funext fun x => hT.phase h hp x θ)

include hp in
theorem normal : T.V plus p θ = T.V minus p (-θ) := by
  have h₁ : T.raised plus p θ = T.raised minus p (-θ) := by
    rw [TransportedDatum.raised,TransportedDatum.raised,hT.momentum h hp]
  rw [TransportedDatum.V,TransportedDatum.V,TransportedDatum.b,TransportedDatum.b,
    hT.momentum h hp,h₁]

include hp in
theorem velocity : rayVelocity T plus θ p = rayVelocity T minus (-θ) p := by
  rw [rayVelocity,rayVelocity,hT.normal h hp]

theorem flow {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    h.flow plus θ (t,x) = h.flow minus (-θ) (t,x) :=
  (h.isFlow minus (-θ)).unique x (fun t => h.flow plus θ (t,x)) ((h.isFlow plus θ).initial x)
    (fun s hs => by
      rw [← hT.velocity h (p := (s,h.flow plus θ (s,x))) hs]
      exact (h.isFlow plus θ).solution x s hs) ht

theorem back {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    h.back plus θ (t,x) = h.back minus (-θ) (t,x) := by
  have h₁ := hT.flow h θ ht (h.back plus θ (t,x))
  rw [(h.isFlow plus θ).right t ht] at h₁
  exact ((congrArg (fun z => h.back minus (-θ) (t,z)) h₁).trans
    ((h.isFlow minus (-θ)).left t ht _)).symm

/-- **The reflected graph charts agree** when the same projection basis is used for both. -/
theorem graph (L : LabelCharts h)
    (hb : ∀ i, (L.plane plus θ i : Space) = (L.plane minus (-θ) i : Space)) {t : ℝ}
    (ht : t ∈ Icc 0 S) : (∀ x, (L.graph plus θ t).symm x = (L.graph minus (-θ) t).symm x) ∧
      ∀ q, L.graph plus θ t q = L.graph minus (-θ) t q := by
  have hs (x : Space) : (L.graph plus θ t).symm x = (L.graph minus (-θ) t).symm x := by
    rw [L.graph_symm plus θ t ht,L.graph_symm minus (-θ) t ht,hT.back h θ ht]
    refine Prod.ext (hT _ θ) (congrArg (WithLp.toLp 2) (funext fun i => ?_))
    rw [hb i]
  refine ⟨hs,fun q => ?_⟩
  have he := hs (L.graph plus θ t q)
  rw [(L.graph plus θ t).symm_apply_apply] at he
  exact ((congrArg (L.graph minus (-θ) t) he).trans
    ((L.graph minus (-θ) t).apply_symm_apply _)).symm

include hp in
/-- The screen orientations of the reflected pair agree. -/
theorem screenVolume (o : T.slab.Oriented) (X Y : ℝ × Space) :
    screenVolume T o plus θ p X Y = Provisional.screenVolume T o minus (-θ) p X Y := by
  have hN : (T.phase plus).N p θ = (T.phase minus).N p (-θ) :=
    (T.phase_N hp).trans ((congrArg (Prod.mk 0) (hT.normal h hp θ)).trans (T.phase_N hp).symm)
  rw [Provisional.screenVolume,Provisional.screenVolume,hN]

/-- A basis which is positive for one chart of the pair is positive for the other one. -/
theorem positive {o : T.slab.Oriented} {θ : Sphere} {C : FaceChart T plus θ}
    {C' : FaceChart T minus (-θ)} (hX : ∀ q, C.X (0,q) = C'.X (0,q)) (hC : C.Positive o) :
    C'.Positive o := by
  rw [FaceChart.positive_iff] at hC ⊢
  intro q
  have ht (i : Fin 2) : C.tangent (0,q) i = C'.tangent (0,q) i :=
    Prod.ext rfl (congrArg (fun f : FaceLabels → Space =>
      fderiv ℝ f q (0,EuclideanSpace.basisFun _ ℝ i)) (funext hX))
  have h₁ := hC q
  rwa [hX,ht,ht,hT.screenVolume h (p := (0,C'.X (0,q))) (zero_time T)] at h₁

end Reflected

/-! ### Common projection bases -/

/-- The same orthonormal basis at the opposite angle. -/
def oppositeBasis {θ : Sphere} (a : AngularBasis (-θ)) : AngularBasis θ :=
  a.map (LinearIsometryEquiv.ofEq _ _ (Initial.SignedChart.plane_neg θ))

theorem oppositeBasis_apply {θ : Sphere} (a : AngularBasis (-θ)) (i : Fin 2) :
    (oppositeBasis a i : Space) = a i := by
  rw [oppositeBasis,OrthonormalBasis.map_apply]
  exact LinearIsometryEquiv.coe_ofEq_apply _ (a i)

/-- The planes of a family of label charts are common for the reflected pairs. -/
def LabelCharts.CommonBases {h : UniformDatum T Λ} (L : LabelCharts h) : Prop :=
  ∀ (θ : Sphere) (i : Fin 2), (L.plane plus θ i : Space) = (L.plane minus (-θ) i : Space)

/-- **Records with common bases.** Charts in all bases give a record in positive graph bases which
are common for all reflected pairs, and in given round bases. -/
theorem exists_commonRecord {h : UniformDatum T Λ} {o : T.slab.Oriented} (hT : Reflected T)
    (hK : 1 ≤ K) (H : ∀ plane round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
      ∃ L : LabelCharts h, L.plane = plane ∧ L.round = round ∧ TailCharts L o K)
    (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ) :
    ∃ R : QualitativeRecord h o, R.round = round ∧ R.CommonBases ∧
      TailCharts R.toLabelCharts o K := by
  obtain ⟨R₀,-,-⟩ := exists_record hK H round
  let f : ∀ θ : Sphere, AngularBasis θ := fun θ => R₀.plane plus θ
  let plane : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ := fun σ θ =>
    if σ = plus then f θ else oppositeBasis (f (-θ))
  have hne : (minus : Sign) ≠ plus := fun h => by
    have := congrArg Subtype.val h
    norm_num [plus,minus] at this
  obtain ⟨L,hL,hr,hc⟩ := H plane round
  have hb : L.CommonBases := fun θ i => by
    have h₁ : L.plane plus θ = f θ := by rw [hL]; exact if_pos rfl
    have h₂ : L.plane minus (-θ) = oppositeBasis (f (-(-θ))) := by rw [hL]; exact if_neg hne
    rw [h₁,h₂,oppositeBasis_apply]
    have h₃ : ∀ θ' : Sphere, θ' = θ → (f θ i : Space) = f θ' i := by
      rintro _ rfl
      rfl
    exact h₃ _ (neg_neg θ)
  have hp (θ : Sphere) : (L.graphChart plus θ).Positive o := by
    have h₁ : L.plane plus θ = R₀.plane plus θ := by rw [hL]; exact if_pos rfl
    have hX : ∀ x, (L.graph plus θ 0).symm x = (R₀.graph plus θ 0).symm x := fun x => by
      rw [L.graph_symm plus θ 0 (zero_time T),R₀.graph_symm plus θ 0 (zero_time T),h₁]
    refine (R₀.positive plus θ).congr fun q => ?_
    have h₂ := hX (L.graph plus θ 0 q)
    rw [(L.graph plus θ 0).symm_apply_apply] at h₂
    exact ((congrArg (R₀.graph plus θ 0) h₂).trans
      ((R₀.graph plus θ 0).apply_symm_apply _)).symm
  have hm (θ : Sphere) : (L.graphChart minus (-θ)).Positive o :=
    hT.positive h (C := L.graphChart plus θ)
      (fun q => (hT.graph h θ L (hb θ) (zero_time T)).2 q) (hp θ)
  have hs (σ : Sign) (θ : Sphere) : (L.graphChart σ θ).Positive o := by
    rcases σ.property with hσ | hσ
    · obtain rfl : σ = minus := Subtype.ext hσ
      have h₁ := hm (-θ)
      rwa [neg_neg] at h₁
    · obtain rfl : σ = plus := Subtype.ext hσ
      exact hp θ
  exact ⟨hc.record hK hs,hr,hb,hc⟩

end Curvature.Strategy.Provisional
