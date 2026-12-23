import Curvature.Dispersive.Rays.Fields
import Curvature.Optical.AngularGeometry.NullFrame
import Curvature.Strategy.Provisional.Ordinary.FaceMeasure
import Curvature.Strategy.Provisional.Ordinary.LapseArrays
import Curvature.Strategy.Provisional.Ordinary.NullSizes

/-!
# The null components on a full face

Lemma `st:fd152-2:flux`. On every full face of either sign the five norms in `L²(n dt dA_t)` of
`(α,β,ρ,ς,β̲)` sum to at most `(2 + 2√2)m ≤ 16m`. The components are the ones of
`st:mainresultpres:retained-null:algebra` for `L = T + V` with `V = b∇v_σ`, and their sizes agree
with the ones of `st:bel:null-def` in every Lorentz frame with first vectors `T` and `V`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel.Null (Index axis outgoing incoming squareSq vectorSq)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Observer (LorentzFrame)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.GoodRows (sizes sizes_congr)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval

section Fields
variable {S : ℝ} (T : TransportedDatum S) (o : T.slab.Oriented) (σ : Sign) (θ : Sphere)

/-- The curvature `α(X,Y) = R(L,X,L,Y)`. -/
def alphaField : SlotField 2 := fun p => two ((T.phase σ).alpha p θ)

/-- The curvature `β(X) = ½R(X,L,B,L)`. -/
def betaField : SlotField 1 := fun p => one ((T.phase σ).beta p θ)

/-- The curvature `ρ = ¼R(B,L,B,L)`. -/
def rhoField : SlotField 0 := fun p => Dispersive.Rays.scalar _ ((T.phase σ).rho p θ)

/-- The curvature `ς = ¼(⋆R)(B,L,B,L)`. -/
def sigmaField : SlotField 0 := fun p => Dispersive.Rays.scalar _ ((T.phase σ).sigma o p θ)

/-- The curvature `β̲(X) = ½R(X,B,B,L)`. -/
def betaBarField : SlotField 1 := fun p => one (Dispersive.Rays.betaBar (T.phase σ) p θ)

/-- The five screen lengths of `(α,β,ρ,ς,β̲)`. -/
def nullLengths (p : Event) : Fin 5 → ℝ :=
  ![(T.phase σ).size p θ (alphaField T σ θ p),(T.phase σ).size p θ (betaField T σ θ p),
    (T.phase σ).size p θ (rhoField T σ θ p),(T.phase σ).size p θ (sigmaField T o σ θ p),
    (T.phase σ).size p θ (betaBarField T σ θ p)]

/-- The sum of the five `L²(n dt dA_t)` norms of `(α,β,ρ,ς,β̲)` over `[0,r]`. -/
def fluxRow (c r : ℝ) : ℝ≥0∞ :=
  bulkNorm T σ θ c r 2 (alphaField T σ θ) + bulkNorm T σ θ c r 2 (betaField T σ θ) +
    bulkNorm T σ θ c r 2 (rhoField T σ θ) + bulkNorm T σ θ c r 2 (sigmaField T o σ θ) +
      bulkNorm T σ θ c r 2 (betaBarField T σ θ)

theorem fluxRow_eq (c r : ℝ) : fluxRow T o σ θ c r =
    ∑ i, eLpNorm (fun p => nullLengths T o σ θ p i) 2 (faceMeasure T σ θ c r) := by
  rw [Fin.sum_univ_five]
  rfl

variable {T} {p : Event}

/-- In every Lorentz frame with first vectors `T` and `V` the five lengths are the sizes of the
components of `st:bel:null-def`. -/
theorem nullLengths_eq (hp : p.1 ∈ Icc 0 S) {b : Basis Slot ℝ (ℝ × Space)}
    (hb : LorentzFrame (T.slab.flat p).toLinearMap b 0) (h₀ : b 0 = T.slab.T p)
    (h₃ : b 3 = (T.phase σ).N p θ) :
    nullLengths T o σ θ p = sizes b (T.slab.flat p) (T.slab.curv p) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨f,hf⟩ := PositivePhase.exists_frame (P := T.phase σ) hp hθ (o.fibre p)
  have hw := hf.weyl hp hθ T.vacuum
  rw [sizes_congr hw hb (hf.lorentz hp hθ) (h₀.trans hf.time.symm) (h₃.trans hf.normal.symm)]
  have hs := hf.screenPair hp hθ
  have hL : outgoing f = (T.phase σ).L p θ := congrArg₂ (· + ·) hf.time hf.normal
  have hB : incoming f = (T.phase σ).B p θ := congrArg₂ (· - ·) hf.time hf.normal
  have e₀ : (T.phase σ).size p θ (alphaField T σ θ p) =
      √(squareSq (Bel.Null.alpha f (T.slab.curv p))) := by
    refine (hs.size_two hp hθ _).trans (congrArg Real.sqrt ?_)
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      congrArg (· ^ 2) (hf.alpha hp hθ a c)
  have e₁ : (T.phase σ).size p θ (betaField T σ θ p) =
      √(vectorSq (Bel.Null.beta f (T.slab.curv p))) := by
    refine (hs.size_one hp hθ _).trans (congrArg Real.sqrt ?_)
    exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (hf.beta hp hθ a)
  have e₂ : (T.phase σ).size p θ (rhoField T σ θ p) = |Bel.Null.rho f (T.slab.curv p)| :=
    (size_scalar _).trans (congrArg abs (hf.rho hp hθ))
  have e₃ : (T.phase σ).size p θ (sigmaField T o σ θ p) =
      |Bel.Null.sigma f (T.slab.curv p) (T.slab.flat p) f.orientation| := by
    refine (size_scalar _).trans (congrArg abs ?_)
    rw [hf.oriented hp hθ]
    exact PositivePhase.Frame.sigma hp hθ o hf
  have e₄ : (T.phase σ).size p θ (betaBarField T σ θ p) =
      √(vectorSq (Bel.Null.betaBar f (T.slab.curv p))) := by
    refine (hs.size_one hp hθ _).trans (congrArg Real.sqrt ?_)
    refine Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) ?_
    rw [Dispersive.Rays.betaBar_apply,hs.fix hp hθ,Bel.Null.betaBar,NormalSlab.value_curv,hB,hL]
  rw [nullLengths,sizes,e₀,e₁,e₂,e₃,e₄]

theorem nullLengths_nonneg (i : Fin 5) : 0 ≤ nullLengths T o σ θ p i := by
  fin_cases i <;> exact PositivePhase.size_nonneg _ _

end Fields

section Pair
variable {S : ℝ} {B : Framed S} (Q : PhasePair B) (hS : S ≤ 1) (hv : B.Vacuum) (hm : B.Maximal)
    (o : B.product.Oriented) (σ : Sign) (θ : Sphere) {p : Event}

/-- The null generator of the increasing phase `-v_σ` is the vector `T + σ∇u_σ/|∇u_σ|`. -/
theorem generator_eq (hp : p.1 ∈ Icc 0 S) :
    ((Q.transported hS hv hm).phase σ).L p θ = Q.L σ θ p := by
  let T := Q.transported hS hv hm
  have hs := TransportedDatum.sign_sq σ
  have hg : Q.grad σ θ p = σ.val • T.raised σ p θ := T.grad_u hp
  have hr : T.raised σ p θ = σ.val • Q.grad σ θ p := by rw [hg,smul_smul,hs,one_smul]
  have hl : Q.slope σ θ p = T.slab.length p (T.raised σ p θ) := by
    change B.product.length p (Q.grad σ θ p) = _
    rw [hg]
    refine (T.length_smul σ.val _).trans ?_
    rw [TransportedDatum.sign_abs,one_mul]
  have hN : (T.phase σ).N p θ = (0,Q.N σ θ p) := by
    refine (T.phase_N hp).trans (Prod.ext rfl ?_)
    change T.b σ p θ • T.raised σ p θ = (σ.val / Q.slope σ θ p) • Q.grad σ θ p
    rw [hl,← T.b_inv hp,hr,smul_smul,div_inv_eq_mul,mul_comm]
  exact congrArg (B.T p + ·) hN

/-- The five lengths are bounded by the length of `R(·,·,·,L)` in the adapted frame. -/
theorem nullLengths_le (hp : p.1 ∈ Icc 0 S) (i : Fin 5) :
    nullLengths (Q.transported hS hv hm) o σ θ p i ≤
      nullFactor i * arrayNorm (Q.RL σ θ p) := by
  let T := Q.transported hS hv hm
  have hz : p ∈ slab S := ⟨hp,mem_univ _⟩
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨f,hf⟩ := PositivePhase.exists_frame (P := T.phase σ) hp hθ (o.fibre p)
  have hw := hf.weyl hp hθ T.vacuum
  have hb := hf.lorentz hp hθ
  have hc : LorentzFrame (T.slab.flat p).toLinearMap (B.frame p) 0 := by
    rw [flat_form hp]
    exact B.ortho p hz
  have h₀ : f 0 = B.frame p 0 := hf.time.trans (B.adapted p hz).symm
  have hL : outgoing f = Q.L σ θ p :=
    (congrArg₂ (· + ·) hf.time hf.normal).trans (generator_eq Q hS hv hm σ θ hp)
  have he : slotLength (B.frame p) (T.slab.curv p) (Q.L σ θ p) = arrayNorm (Q.RL σ θ p) := by
    refine congrArg arrayNorm (funext fun a => ?_)
    rw [NormalSlab.value_curv]
    exact B.product_four p _ _ _ _
  rw [nullLengths_eq o σ θ hp hb hf.time hf.normal,← he,← slotLength_congr hb hc h₀ hw,← hL]
  exact sizes_le hw hb i

/-- The five norms on a face are bounded by the flux through the corresponding level. -/
theorem fluxRow_le (c : ℝ) : fluxRow (Q.transported hS hv hm) o σ θ c S ≤
    ENNReal.ofReal (2 + 2 * √2) * Q.flux σ θ (σ.val*c) 0 := by
  have hf : eLpNorm (fun p => arrayNorm (Q.RL σ θ p)) 2
      (faceMeasure (Q.transported hS hv hm) σ θ c S) = Q.flux σ θ (σ.val*c) 0 := by
    rw [eLpNorm_face,PhasePair.flux]
    have hu : {q : B.times × Space | q.1.val ∈ Icc 0 S} = univ :=
      eq_univ_of_forall fun q => q.1.property
    rw [hu,Measure.restrict_univ]
    rfl
  rw [fluxRow_eq,← nullFactor_sum,ENNReal.ofReal_sum_of_nonneg fun i _ => nullFactor_nonneg i,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hf]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
  filter_upwards [faceMeasure_ae (Q.transported hS hv hm) σ θ c] with p hp
  refine (Real.norm_of_nonneg
    (nullLengths_nonneg (T := Q.transported hS hv hm) o σ θ i)).trans_le ?_
  refine (nullLengths_le Q hS hv hm o σ θ hp.1 i).trans_eq ?_
  exact congrArg (nullFactor i * ·) (Real.norm_of_nonneg (arrayNorm_nonneg _)).symm

end Pair

theorem two_root_le : 2 + 2 * √2 ≤ (16:ℝ) := by
  have h : √2 ≤ 7 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [h]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d m : ℝ}

/-- The five norms on a full face under the bootstrap bounds, with the constant `2 + 2√2`. -/
theorem Geometry.Bounds.fluxRow {G : Geometry S d} (h : G.Bounds m)
    (o : G.transported.slab.Oriented) (σ : Sign) (θ : Sphere) (a : ℝ) :
    Provisional.fluxRow G.transported o σ θ a S ≤ ENNReal.ofReal ((2 + 2 * √2) * m) := by
  have h0 : 0 ≤ 2 + 2 * √2 := by positivity
  refine (fluxRow_le G.phases G.time G.vacuum G.maximal o σ θ a).trans ?_
  rw [ENNReal.ofReal_mul h0]
  exact mul_le_mul_right (h.b2 σ θ (σ.val*a) 0 ⟨le_rfl,G.length⟩) _

variable {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    (I : Inputs P D hs S d z)

/-- **Lemma** `st:fd152-2:flux`, first part. On every full face, for either orientation, the five
`L²(dν_H)` norms of `(α,β,ρ,ς,β̲)` sum to at most `16m`. -/
theorem Inputs.flux (o : I.transported.slab.Oriented) (σ : Sign) (θ : Sphere) (a : ℝ) :
    fluxRow I.transported o σ θ a S ≤ ENNReal.ofReal (16 * z.m) :=
  (I.bounds.fluxRow o σ θ a).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right two_root_le z.m_mem.1.le))

/-- The same bound for the components of `st:bel:null-def`, in all Lorentz frames of the face with
first vectors `T` and `V`. -/
theorem Inputs.flux_bel (σ : Sign) (θ : Sphere) (a : ℝ) {b : Event → Basis Slot ℝ (ℝ × Space)}
    (hb : ∀ p : Event, p.1 ∈ Icc 0 S →
      LorentzFrame (I.transported.slab.flat p).toLinearMap (b p) 0)
    (h₀ : ∀ p : Event, p.1 ∈ Icc 0 S → b p 0 = I.transported.slab.T p)
    (h₃ : ∀ p : Event, p.1 ∈ Icc 0 S → b p 3 = (I.transported.phase σ).N p θ) :
    ∑ i, eLpNorm (fun p => sizes (b p) (I.transported.slab.flat p) (I.transported.slab.curv p) i) 2
      (faceMeasure I.transported σ θ a S) ≤ ENNReal.ofReal (16 * z.m) := by
  refine le_of_eq_of_le ?_ (I.flux I.orientation σ θ a)
  rw [fluxRow_eq]
  refine Finset.sum_congr rfl fun i _ => eLpNorm_congr_ae ?_
  filter_upwards [faceMeasure_ae I.transported σ θ a] with p hp
  rw [nullLengths_eq I.orientation σ θ hp.1 (hb p hp.1) (h₀ p hp.1) (h₃ p hp.1)]

end Curvature.Strategy.Provisional
