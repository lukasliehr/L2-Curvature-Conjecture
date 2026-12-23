import Curvature.Coulomb.TimeRecord.Window.Verification
import Curvature.Coulomb.InitialFrame.Result
import Curvature.LowReference.CrossingCoefficients
import Curvature.Strategy.Restrict.Small
import Curvature.Terminal.FrameCover
import Curvature.Terminal.PreparedDatum
import Curvature.Terminal.PreparedInput

/-!
# Compact framed reference developments

Definition `st:low-reference:development`, items 1 and 2. A selected product on `[0,a]` belongs to
one prepared input in the labels `x = z/4` and to the numbers `d_buf`, `C_buf`. It is a smooth
admissible normalized maximal development of the physical pair with a framed cover, coefficient
paths, a phased product, a finite chart comparison and the normalized potential. The frame starts at
the canonical frame `f₀`, the phases start at `p_σ`, and at time zero (S2) and the bound of the
initial sum hold.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected

open Angular (Sphere)
open Coulomb (formField)
open Coulomb.InitialFrame (SmallDatum initialFrame)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Sign plus minus)
open Restart.GraphSlab (interval)
open Strategy (Pair Slab)
open Strategy.Provisional (PhasePair)
open Temporal (Leaf inclusion)
open Terminal (ChartComparison FramedDevelopment InputChoices PreparedInput spatialFrame)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

/-- The numbers `d_buf > 0` and `C_buf ≥ 1`. They are fixed before the input. -/
structure BufferNumbers where
  dbuf : ℝ
  Cbuf : ℝ
  pos : 0 < dbuf
  one_le : 1 ≤ Cbuf

/-- The canonical initial spatial frame `f₀` of `st:coulomb:initial`. It depends only on the metric
`g₀(x) = g_o(4x)`. -/
def startFrame (D : PreparedInput P) : Fin 3 → X → X := initialFrame D.metric

/-- The conditions on the input: `d ≤ d_buf`, and the physical pair is a datum of
`st:coulomb:initial`, which supplies the frame `f₀`. -/
structure Admitted (N : BufferNumbers) (D : PreparedInput P) : Prop where
  size_le : D.d ≤ N.dbuf
  datum : SmallDatum D.metric (formField D.second)

/-- The sum `N_init` of the eleven norms on the initial leaf with its volume. The connection
coefficients and the potential B enter by their independent lowered entries, `∂` and `∂∂` are the
first and the ordered second spatial frame derivatives, and the curvature has the observer norm. All
derivatives at the initial leaf are one sided. -/
def initialSum (S : Slab.{u}) (B : Fin 3 × Pair → S.M → ℝ) : ℝ≥0∞ :=
  S.slice 2 (S.len S.R) 0 + S.slice 2 (S.len S.A) 0 + S.slice 2 (S.len (S.grad S.A)) 0 +
    S.slice 2 (S.len (S.time S.A)) 0 + S.slice 4 (S.len S.A₀) 0 +
    S.slice 2 (S.len (S.grad S.A₀)) 0 + S.slice 3 (S.len (S.grad S.A₀)) 0 +
    S.slice (3/2) (S.len (S.grad (S.grad S.A₀))) 0 + S.slice 2 (S.len (S.grad B)) 0 +
    S.slice 2 (S.len (S.grad (S.grad B))) 0 + S.slice 2 (S.len (S.grad (S.time B))) 0

/-- **Definition** `st:low-reference:development`, items 1 and 2. A selected product on `[0,a]` for
the prepared input D and the numbers `d_buf`, `C_buf`. The input has the pair
`(g₀,k₀)(x) = (g_o(4x),4k_o(4x))` and the size `d` of its weighted norms. The reversed input is
`D.reversed`. -/
structure SelectedProduct (N : BufferNumbers) (D : PreparedInput P) (a : ℝ) where
  admitted : Admitted N D
  M : Type u
  [topology : TopologicalSpace M]
  [charts : ChartedSpace (EuclideanHalfSpace 4) M]
  [manifold : IsManifold (𝓡∂ 4) ∞ M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  positive : 0 < a
  g : BilinearField (𝓡∂ 4) M
  t : M → ℝ
  [leafCharts : ∀ s : interval positive, ChartedSpace X (Leaf (interval positive).toDomain t s)]
  [leafManifold : ∀ s : interval positive,
    IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval positive).toDomain t s)]
  /-- The embedding `ι` of the labels and the smooth normal parametrization `X`. -/
  ι : X → M
  F : ℝ × X → M
  development : Development D.space.datum (𝓡∂ 4) (interval positive) g t ι F
  /-- Smoothness, admissibility and the adapted Coulomb frame with a framed cover. -/
  framed : FramedDevelopment positive development
  /-- The paths, the finite comparison, the positive lower bound of the lapse and the tails. -/
  coefficients : ∃ Λ ν : ℝ,
    CrossingCoefficients development (Diffeomorph.refl 𝓘(ℝ,X) X ∞) 0 a Λ ν
  phases : PhasePair framed.product
  comparison : ∃ C : ℝ, ChartComparison phases C
  /-- The smooth slice-normalized potential. -/
  B : Fin 3 × Pair → M → ℝ
  potential : framed.IsPotential B
  start_frame : ∀ j x, spatialFrame framed.product j (0,x) = startFrame D j x
  start_phase : ∀ σ x θ, phases.u σ (0,x,θ) = D.phase σ (x,θ)
  /-- The condition (S2) of `st:strategyoftheproof:setting`. -/
  data : ∀ ε ∈ Ioc (0:ℝ) 1, N.Cbuf * D.d ≤ ε → ∃ hc : ConnectedSpace
    (framed.slab.Leaf framed.slab.zero), Reduction.SmallData (framed.slab.datum _ hc) ε
  /-- The bound `N_init ≤ C_buf d`. -/
  initial : initialSum framed.slab B ≤ ENNReal.ofReal (N.Cbuf * D.d)

namespace SelectedProduct

attribute [instance] topology charts manifold hausdorff countable leafCharts leafManifold

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)

/-- The spacetime with its adapted frame. -/
abbrev slab : Slab.{u} := R.framed.slab

/-- The framed product `[0,a] × ℝ³` in the original normal labels. -/
abbrev product : Framed a := R.framed.product

/-- The labels `ι₀` of the initial leaf. -/
def label : X ≃ₘ^∞⟮S₃,S₃⟯ R.slab.Leaf R.slab.zero := Coulomb.TimeRecord.initialLabels R.framed

theorem label_val (x : X) : (R.label x).val = R.ι x :=
  Coulomb.TimeRecord.initialLabels_val R.framed x

/-- The label map `P = pr₂ ∘ X⁻¹`. -/
def labelMap : R.M → X := R.development.product.label

/-- The product identities of the development: `X⁻¹ = (t̄,P)`, `X_s⁻¹ = P ∘ j_s`, `X₀ = ι₀` and
`j₀ ∘ ι₀ = ι`, where `X_s` is the corestriction of X to the full fibre. -/
theorem product_identities :
    (∀ q, R.t q ∈ Icc 0 a ∧ R.F (R.t q,R.labelMap q) = q) ∧
    (∀ s ∈ Icc 0 a, ∀ x, R.t (R.F (s,x)) = s ∧ R.labelMap (R.F (s,x)) = x) ∧
    (∀ (s : interval R.positive) x, (R.development.slice s x).val = R.F (s,x)) ∧
    (∀ (s : interval R.positive) q, (R.development.slice s).symm q = R.labelMap q.val) ∧
    (∀ x, R.development.slice ⟨0,(interval R.positive).zero⟩ x = R.development.initialMap x) ∧
    ∀ x, (R.development.initialMap x).val = R.ι x := by
  refine ⟨fun q => ⟨R.development.space.slab.values q,Terminal.FrameCover.point_labels
    R.development q⟩,fun s hs x => ?_,fun _ _ => rfl,R.development.slice_inverse,fun _ => rfl,
    R.development.initial⟩
  have h := Terminal.FrameCover.labels_point R.development (z := (s,x)) ⟨hs,mem_univ _⟩
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

/-- The leaf tensors of the product are the pullbacks by `X_s`, the lapse is evaluated along
`j_s ∘ X_s`, and the initial pair is `(g₀,k₀)`. -/
theorem leaf_tensors :
    (∀ s : interval R.positive,
      R.product.leafMetric s = inducedField S₃ S₃ (R.development.slice s) (inducedField S₃ A₄
        (inclusion (interval R.positive).toDomain R.t s) R.g) ∧
      framedSecond R.product s = inducedField S₃ S₃ (R.development.slice s)
        (R.development.space.spacelike s).k ∧
      ∀ x, R.product.n (s,x) = lapse A₄ R.g R.t (R.development.slice s x).val) ∧
    inducedField S₃ S₃ R.development.initialMap (inducedField S₃ A₄
      (inclusion (interval R.positive).toDomain R.t ⟨0,(interval R.positive).zero⟩) R.g) =
        D.metric ∧
    inducedField S₃ S₃ R.development.initialMap
      (R.development.space.spacelike ⟨0,(interval R.positive).zero⟩).k = D.second := by
  refine ⟨fun s => ⟨?_,?_,fun _ => rfl⟩,R.development.initial_pullback⟩
  · exact (Strategy.NormalGraph.collar_labels R.positive R.development R.framed.smooth s).2.2.2.1
  · refine Eq.trans (funext fun x => ?_)
      (Strategy.NormalGraph.collar_labels R.positive R.development R.framed.smooth s).2.2.2.2.1
    ext v w
    exact (Framed.product_k _ (s.val,x) v w).trans
      ((Strategy.NormalGraph.collar_basis R.positive R.development R.framed.smooth R.framed.frame
        R.framed.orthonormal R.framed.first R.framed.smooth_frame (z := (s.val,x))
          ⟨s.property,mem_univ _⟩).2.2.2.2.2.2.2.2.2.2.2 v w)

/-- The frame starts with `e₀ = T`, and in the labels `∂_t = nT`, also as one-sided derivatives at
the caps. The phases satisfy `Tu_σ = -σ|∇u_σ|` with `|∇u_σ| > 0`. -/
theorem time_direction :
    (∀ q, R.framed.frame q 0 = normal A₄ R.g R.t q) ∧
    (∀ z ∈ Optical.Lapse.slab a, Optical.Lapse.Labels.push A₄ R.g R.t R.F z (1,0) =
      lapse A₄ R.g R.t (R.F z) • normal A₄ R.g R.t (R.F z) ∧
      ∀ b, R.F z ∈ (extChartAt A₄ b).source → HasDerivWithinAt
        (fun r => extChartAt A₄ b (R.F (r,z.2)))
        (chartD A₄ b (R.F z) (Optical.Lapse.Labels.push A₄ R.g R.t R.F z (1,0))) (Icc 0 a) z.1) ∧
    ∀ σ, ∀ z ∈ Optical.Lapse.slab a, ∀ θ,
      R.product.product.rate z (fun q => R.phases.u σ (q.1,q.2,θ)) =
        -σ.val * R.product.product.length z
          (R.product.product.grad z fun q => R.phases.u σ (q.1,q.2,θ)) ∧
      0 < R.product.product.length z
        (R.product.product.grad z fun q => R.phases.u σ (q.1,q.2,θ)) := by
  refine ⟨R.framed.first,fun z hz => ?_,fun σ z hz θ =>
    ⟨R.phases.equation σ z hz.1 θ,R.phases.slope_pos σ θ hz⟩⟩
  have h := Strategy.NormalGraph.collar_basis R.positive R.development R.framed.smooth
    R.framed.frame R.framed.orthonormal R.framed.first R.framed.smooth_frame hz
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩

/-- The initial values `u_-(0,x,ω) = U(x,ω)` and `u_in(x,ω) = u_+(0,x,ω) = -U(x,-ω)`. -/
theorem initial_values (x : X) (θ : Sphere) :
    R.phases.u minus (0,x,θ) = D.U (x,θ) ∧ R.phases.u plus (0,x,θ) = -D.U (x,-θ) :=
  ⟨(R.start_phase minus x θ).trans (D.phase_minus x θ),
    (R.start_phase plus x θ).trans (D.phase_plus x θ)⟩

end SelectedProduct

end Curvature.LowReference.Selected
