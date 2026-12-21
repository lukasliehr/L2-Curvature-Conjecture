import Curvature.Atoms.Setting.Measures
import Curvature.Atoms.Setting.Screen
import Curvature.Atoms.Setting.Strip
import Mathlib.Data.EReal.Operations

/-!
# Time-labelled null families and the regional balance

Definition 105.2 (`st:bobo6:setting`), parts (N), (H0), (H1), (H2),
(H4) and (H5). A family may contain embeddings with different face
carriers. The birth time is part of the membership data, including
when the face or its birth section is empty.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms
open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M]

universe v

/-- A face in the original coordinates of its birth strip. Its parameter
manifold can vary from one element of a family to another. -/
structure Face (g : BilinearField A M) (J : Time.Domain) (t : M → ℝ) (b : ℝ) where
  birth : J
  before : birth.val < b
  carrier : Type v
  [top : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [countable : SecondCountableTopology carrier]
  [meas : MeasurableSpace carrier]
  [borel : BorelSpace carrier]
  [charts : ChartedSpace (EuclideanHalfSpace 3) carrier]
  [manifold : IsManifold (𝓡∂ 3) ∞ carrier]
  j : carrier → M
  face : NullFace A g t birth.val b j

attribute [instance] Face.top Face.hausdorff Face.countable Face.meas Face.borel
  Face.charts Face.manifold

namespace Face
variable {g : BilinearField A M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A g} (H : Face g J t b)

/-- Insert a section point into the actual leaf of the full slab. -/
def leafMap (s : J) (p : Section (t ∘ H.j) s.val) : Leaf J t s :=
  ⟨H.j p.val, p.property⟩

omit [IsManifold (𝓡∂ 4) ∞ M] in
theorem leaf_range (s : J) :
    range (H.leafMap s) = inclusion J t s ⁻¹' range H.j := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val,rfl⟩
  · rintro ⟨q,hq⟩
    have he : t (H.j q) = s.val := (congrArg t hq).trans p.property
    exact ⟨⟨q,he⟩,Subtype.ext hq⟩

def flux (r s : J) (f : M → ℝ) : ℝ≥0∞ :=
  (1/2) * ∫⁻ q in (t ∘ H.j) ⁻¹' Icc r.val s.val,
    ENNReal.ofReal (H.face.Lf (f ∘ H.j) q ^ 2 + H.face.sectionGradient (f ∘ H.j) q ^ 2)
      ∂H.face.faceMeasure

theorem flux_measurable {f : M → ℝ} (hf : Test A f) :
    Measurable (fun q => ENNReal.ofReal (H.face.Lf (f ∘ H.j) q ^ 2 +
      H.face.sectionGradient (f ∘ H.j) q ^ 2)) := by
  have hc := (Coarea.scalar_contMDiff hf.smooth).comp H.face.smooth
  exact (((H.face.smooth_Lf hc).continuous.pow 2).add
    ((H.face.continuous_sectionGradient hc).pow 2)).measurable.ennreal_ofReal

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : FramedSlab g J t a b o)

/-- One Borel region is fixed before the scalar test. The extended
identity cannot turn infinite flux into a finite real number. -/
def Balance (D : Set M) (r s : J) : Prop :=
  ∀ f : M → ℝ, Test A f →
    (h.cap D f s : EReal) + (H.flux r s f : EReal) =
      ((h.cap D f r - h.source D f : ℝ) : EReal)

def H0 : Prop :=
  ∀ r s : J, H.birth.val ≤ r.val → r.val < s.val →
    ∃ D : Set M, MeasurableSet D ∧ D ⊆ t ⁻¹' Icc r.val s.val ∧ H.Balance h D r s

theorem finite_flux {D : Set M} {r s : J} (hd : H.Balance h D r s)
    {f : M → ℝ} (hf : Test A f) : H.flux r s f < ⊤ := by
  have he := hd f hf
  by_contra! htop
  rw [top_le_iff.mp htop] at he
  simp at he
  rw [← EReal.coe_sub] at he
  exact EReal.coe_ne_top _ he.symm

/-- The actual Riemannian gradient length on a full time leaf. -/
def gradientLength (s : J) (f : Leaf J t s → ℝ) (p : Leaf J t s) :=
  let γ := inducedField S A (inclusion J t s) g
  Coarea.vectorLength γ (gradient S γ f p)

/-- The trace predicate on the birth surface uses the same quarter power
as (H2), including its convention for the empty surface. -/
def trace (f : Leaf J t H.birth → ℝ) (r : ℝ) : Prop :=
  letI := (H.face.charts H.birth.val).charted
  letI := (H.face.charts H.birth.val).manifold
  letI : SecondCountableTopology (Section (t ∘ H.j) H.birth.val) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  Scalar.Trace (H.face.section_metric H.birth.val) (f ∘ H.leafMap H.birth) r

omit [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem trace_eq (f : M → ℝ) (r : ℝ) :
    H.trace (f ∘ inclusion J t H.birth) r ↔ H.face.initialTrace (f ∘ H.j) r := Iff.rfl

def H4 (C : ℝ) : Prop :=
  ∀ f : Leaf J t H.birth → ℝ, ContMDiff S R ∞ f → HasCompactSupport f →
    ∃ r : ℝ, H.trace f r ∧ ENNReal.ofReal r ≤ ENNReal.ofReal C *
      (eLpNorm f 2 (h.slab.volume H.birth) +
        eLpNorm (gradientLength (g := g) H.birth f) 2 (h.slab.volume H.birth))

def H5 (C : ℝ) : Prop :=
  ∀ s : J, H.birth.val ≤ s.val → ∀ f : Leaf J t s → ℝ, ContMDiff S R ∞ f →
    MemLp f 6 (h.slab.volume s) →
    MemLp (gradientLength (g := g) s f) 2 (h.slab.volume s) →
    eLpNorm (f ∘ H.leafMap s) 4 (H.face.area s.val) ^ 4 ≤
      ENNReal.ofReal C * eLpNorm f 6 (h.slab.volume s) ^ 3 *
        eLpNorm (gradientLength (g := g) s f) 2 (h.slab.volume s)

end Face
end Curvature.Atoms
