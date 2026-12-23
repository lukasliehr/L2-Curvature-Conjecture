import Curvature.Strategy.NormalGraph.Prefix
import Curvature.Strategy.Provisional.Inputs
import Curvature.Strategy.Reference.Bootstrap
import Curvature.Strategy.Selected.Signed

/-!
# Selected data

Definition `st:fd152-4:selected`. A selected datum is a reference slab whose initial pair is the
signed physical normalization of a cutoff input and whose seed is the prepared seed of that input.
The slab is a smooth normalized maximal development of the signed pair. Its product is the flow of
`nT` from the base leaf in the original normal labels. The datum contains the collars, the bound of
the distortion and the reference bootstrap. The input is chosen before its sign, and the
preparation and the numbers are fixed before the datum.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Selected

open Angular (Sphere)
open Atoms.NormalizedWeights (scaleH scaleK)
open Extension.Classical (Setup ReferenceData matrixField)
open Harmonic (X)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (CollarCover normalized_data labelProduct)
open Provisional (Choices)
open Restart.GraphSlab (interval)
open RicciCoordinates (form)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

/-- The leaves of a slab over `[0,τ]` are the leaves for the forward interval. -/
instance intervalCharts (S : Slab.{u}) (s : interval S.positive) :
    ChartedSpace X (Leaf (interval S.positive).toDomain S.t s) := S.leafCharts s

instance intervalManifold (S : Slab.{u}) (s : interval S.positive) :
    IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval S.positive).toDomain S.t s) := S.leafManifold s

/-- The numbers of a selected datum: the frame constant `C_I`, the preparation multiplier
`C_prep`, the constants `C₀` and M, the size ε and the bound `d_*` of the distortion. The low
constant `K₀` of the text enters no condition of the definition. -/
structure Numbers where
  CI : ℝ
  Cprep : ℝ
  C₀ : ℝ
  M : ℝ
  ε : ℝ
  d : ℝ
  one_le_CI : 1 ≤ CI
  two_le_Cprep : 2 ≤ Cprep
  one_le_C₀ : 1 ≤ C₀
  one_le_M : 1 ≤ M
  scale : ε ∈ Ioc (0:ℝ) 1
  nonneg : 0 ≤ d

namespace Numbers

variable (q : Numbers)

/-- `m = Mε`. -/
def m : ℝ := q.M * q.ε

/-- `η = C₀m`. -/
def η : ℝ := q.C₀ * q.m

/-- `β = M²ε`. -/
def β : ℝ := q.M ^ 2 * q.ε

theorem m_pos : 0 < q.m := mul_pos (one_pos.trans_le q.one_le_M) q.scale.1

theorem ε_le_m : q.ε ≤ q.m := le_mul_of_one_le_left q.scale.1.le q.one_le_M

theorem m_le_η : q.m ≤ q.η := le_mul_of_one_le_left q.m_pos.le q.one_le_C₀

theorem η_pos : 0 < q.η := q.m_pos.trans_le q.m_le_η

theorem β_eq : q.β = q.M * q.m := by
  rw [β,m]
  ring

/-- The sizes of a provisional prefix when `η ≤ 1`. -/
def sizes (h : q.η ≤ 1) : Provisional.Sizes where
  ε := q.ε
  M := q.M
  η := q.η
  range := q.scale
  one_le := q.one_le_M
  small := q.m_le_η
  unit := h

theorem sizes_eq (h : q.η ≤ 1) : (q.sizes h).m = q.m ∧ (q.sizes h).β = q.β := ⟨rfl,rfl⟩

end Numbers

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

/-- **Definition** `st:fd152-4:selected`. The choices P contain the common preparation with its
Fourier and heat profiles and one pair of uniform inverse witnesses. The labels `R.label` are the
base map `ι₀`, and `R.S.coords R.label` is the normal product `(t,x) ↦ F_{0,t}(ι₀(x))`. The slab
`R.S` contains the adapted orthonormal frame, `R.small` the conditions (S2) and (S5) and the
Coulomb condition, and `R.phases` the original signed phases. The tests of (B9) and (B10) and the
weak domain of the potential are those of `R.S.Φ`. -/
structure Datum (P : Choices p) (q : Numbers) where
  D : CutoffInput p
  small : ENNReal.ofReal q.Cprep * NormalGraph.referenceSize (joined D) ≤ ENNReal.ofReal q.ε
  s : Sign
  threshold : (signed D s).d.η.toReal ≤ P.threshold
  R : ReferenceSlab.{u} A q.CI q.ε
  pair : R.pair = .physical p (signed D s)
  seed : ∀ (x : X) (θ : Sphere),
    R.seed (R.label x,θ) = -P.U (signed D s) threshold (x,-θ)
  development : Development (normalized_data (joined D) s.property.symm).1.datum (𝓡∂ 4)
    (interval R.S.positive) R.S.g R.S.t (fun x => (R.label x).val) (R.S.coords R.label)
  smooth : development.Smooth
  collars : CollarCover R.framed
  shear : R.framed.distortion ≤ ENNReal.ofReal q.d
  bootstrap : R.Bootstrap q.M

namespace Datum

variable {P : Choices p} {q : Numbers} (Y : Datum.{u} P q)

/-- The length S of the time interval. -/
abbrev S : ℝ := Y.R.S.τ

/-- The cutoff input multiplied by the datum sign. -/
abbrev input : CutoffInput p := signed Y.D Y.s

/-- The normal product in the original labels with its adapted frame. -/
abbrev framed : Optical.Lapse.Framed Y.S := Y.R.framed

/-- The prepared seed U of the signed input. -/
def U : Initial.Inversion.Seed := P.U Y.input Y.threshold

theorem length : Y.S ∈ Ioc (0:ℝ) 1 := ⟨Y.R.S.positive,Y.R.small.time⟩

/-- The size of the joined pair: `C_prep d_CE ≤ ε`. -/
theorem weight_le : q.Cprep * weight Y.D ≤ q.ε := by
  have h := Y.small
  rw [← weight_eq,← ENNReal.ofReal_mul (zero_le_two.trans q.two_le_Cprep)] at h
  exact (ENNReal.ofReal_le_ofReal_iff q.scale.1.le).mp h

/-- The framed product of the collars is the framed product of the reference slab. -/
theorem labelProduct_eq : labelProduct Y.R.S.positive Y.development Y.smooth Y.R.S.frame
    Y.R.S.orthonormal Y.R.S.first Y.R.S.smooth = Y.framed := rfl

/-- The base map of the development is the label map of the reference slab. -/
theorem initialMap_eq : Y.development.initialMap = Y.R.label :=
  Diffeomorph.ext fun x => Subtype.ext (Y.development.initial_val x)

/-- The maps of the original normal product `𝒳`: it is the flow of `nT` from the base leaf, its
corestrictions `𝒳_t` are the leaf maps, and its inverse is the clock with the label map P. -/
theorem product_maps :
    (∀ (t : Y.R.S.J) x, Y.R.S.coords Y.R.label (t,x) = Y.R.S.j t (Y.R.S.flow t (Y.R.label x)) ∧
      Y.R.S.coords Y.R.label (t,x) = Y.R.S.j t (Y.R.S.labels Y.R.label t x) ∧
      Y.R.S.t (Y.R.S.coords Y.R.label (t,x)) = t ∧
      Y.development.product.label (Y.R.S.coords Y.R.label (t,x)) = x) ∧
    (∀ y, Y.R.S.coords Y.R.label (Y.R.S.t y,Y.development.product.label y) = y) ∧
    (∀ (t : Y.R.S.J) (y : Y.R.S.Leaf t),
      (Y.R.S.labels Y.R.label t).symm y = Y.development.product.label y.val) ∧
    ∀ x, Y.R.S.coords Y.R.label (0,x) = Y.R.S.j Y.R.S.zero (Y.R.label x) := by
  obtain ⟨-,⟨-,-,h₁,h₂⟩,-,-⟩ := NormalGraph.development_slab Y.development Y.smooth rfl
  have h (t : Y.R.S.J) (x : X) := (h₁ t x).2
  refine ⟨fun t x => ⟨rfl,Y.R.S.coords_labels Y.R.label t x,(h₁ t x).1,h t x⟩,h₂,
    fun t y => ?_,Y.development.initial⟩
  obtain ⟨x,rfl⟩ := (Y.R.S.labels Y.R.label t).surjective y
  exact ((Y.R.S.labels Y.R.label t).symm_apply_apply x).trans (h t x).symm

/-- The tensors of the text: `g(t) = 𝒳_t^* g_t`, `k(t) = 𝒳_t^* k_t` and `n(t) = n ∘ j_t ∘ 𝒳_t`. -/
theorem leaf_fields (t : Y.R.S.J) :
    Y.framed.leafMetric t = inducedField S₃ S₃ (Y.R.S.labels Y.R.label t) (Y.R.S.h t) ∧
    (∀ x v w : X, Y.framed.product.k (t,x) v w =
      inducedField S₃ S₃ (Y.R.S.labels Y.R.label t) (Y.R.S.k t) x v w) ∧
    ∀ x, Y.framed.n (t,x) = Y.R.S.n (Y.R.S.j t (Y.R.S.labels Y.R.label t x)) :=
  ⟨(Y.R.S.framed_metric Y.R.label t).symm,
    fun x v w => (Y.R.S.framed_second Y.R.label t x v w).symm,fun _ => rfl⟩

/-- The cap fields in the labels `x = X/4`: the pair `(g_CE(4x),4s k_CE(4x))` of the signed
input. -/
theorem cap_fields (x : X) : Y.framed.g (0,x) = form (Y.input.h x) ∧
    ∀ v w, Y.framed.product.k (0,x) v w = form (Y.input.l x) v w := by
  have h := Y.R.framed_pair x
  rw [Y.pair] at h
  exact h

theorem cap_dilation (x : X) :
    Y.framed.g (0,x) = form (matrixField (joined Y.D).g ((4:ℝ) • x)) ∧
    ∀ v w, Y.framed.product.k (0,x) v w =
      form ((4 * Y.s.val) • matrixField (joined Y.D).k ((4:ℝ) • x)) v w := by
  obtain ⟨h₁,h₂,-,-⟩ := signed_entries Y.D Y.s x
  rw [← h₁,← h₂]
  exact Y.cap_fields x

/-- The cap values `u_-(0,x,ω) = U(x,ω)` and `u_+(0,x,ω) = -U(x,-ω)`. -/
theorem cap_phases (x : X) (θ : Sphere) :
    Y.R.phases.u ⟨-1,Or.inl rfl⟩ (Y.R.S.coords Y.R.label (0,x),θ) = Y.U (x,θ) ∧
    Y.R.phases.u ⟨1,Or.inr rfl⟩ (Y.R.S.coords Y.R.label (0,x),θ) = -Y.U (x,-θ) := by
  rw [Y.product_maps.2.2.2 x]
  refine ⟨(Y.R.minus _ θ).trans ?_,(Y.R.plus _ θ).trans (Y.seed x θ)⟩
  rw [Y.seed,neg_neg,neg_neg]
  rfl

end Datum

end Curvature.Strategy.Selected
