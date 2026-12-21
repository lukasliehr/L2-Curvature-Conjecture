import Curvature.Geometry.Optical.Smooth

/-!
# Screen fields on an open set

Definition 10.57 (st:geometry:optical-def). A covariant screen field
is represented by its smooth projected extension. The pointwise
restriction and extension identities recover the equivalent description
by forms on the actual screen fibres.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Atlas Tensor

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M}

local notation "I" => 𝓘(ℝ,E)

/-- The fields determining the planes, with regularity and pointwise
orthonormality only on the indicated open set. -/
structure ScreenField (hg : SmoothMetric I g) (U : Set M) where
  isOpen : IsOpen U
  T : TangentField E M
  N : TangentField E M
  smoothT : SmoothOn T U
  smoothN : SmoothOn N U
  valid : ∀ p ∈ U, (Screen.mk (hg.flat p) (T p) (N p)).Valid

namespace ScreenField

variable {hg : SmoothMetric 𝓘(ℝ,E) g} {U W : Set M} (s : ScreenField hg U) {p : M}
    {X Y : TangentField E M} {q : ℕ} {F G : Field E M 0 q}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E}

/-- Restriction to any smaller open domain preserves the representatives. -/
def restrict (ho : IsOpen W) (hw : W ⊆ U) : ScreenField hg W :=
  ⟨ho, s.T, s.N, s.smoothT.mono hw, s.smoothN.mono hw, fun x hx => s.valid x (hw hx)⟩

def fibre (p : M) : Screen (TangentSpace I p) := ⟨hg.flat p, s.T p, s.N p⟩

theorem validAt (hp : p ∈ U) : (s.fibre p).Valid := s.valid p hp

def project (X : TangentField E M) : TangentField E M :=
  fun p => (s.fibre p).proj (X p)

def IsVector (X : TangentField E M) : Prop :=
  SmoothOn X U ∧ ∀ p ∈ U, X p ∈ (s.fibre p).plane

theorem smooth_project (hX : SmoothOn X U) : SmoothOn (s.project X) U :=
  (hX.add_section ((smooth_pair hg s.isOpen s.smoothT hX).smul_section s.smoothT)).sub_section
    ((smooth_pair hg s.isOpen s.smoothN hX).smul_section s.smoothN)

theorem isVector_project (hX : SmoothOn X U) : s.IsVector (s.project X) :=
  ⟨s.smooth_project hX, fun _ hp => (s.validAt hp).proj_mem _⟩

theorem project_eq (hX : s.IsVector X) (hp : p ∈ U) : s.project X p = X p :=
  (s.fibre p).proj_eq (hX.2 p hp)

/-- Any vector in the plane extends to a local smooth screen field. -/
theorem local_extension (hp : p ∈ U) (v : (s.fibre p).plane) :
    ∃ (W : Set M) (ho : IsOpen W) (hw : W ⊆ U) (X : TangentField E M),
      p ∈ W ∧ (s.restrict ho hw).IsVector X ∧ X p = v := by
  let c := chartAt E p
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hx : p ∈ c.source := mem_chart_source _ _
  let Y := constantField c (differential hc hx v)
  have he : Y p = v := by
    apply (differential hc hx).injective
    rw [← vectorCoords_apply hc hx]
    exact constantField_coords hc _ (c.map_source hx)
  let W := c.source ∩ U
  have ho : IsOpen W := c.open_source.inter s.isOpen
  have hw : W ⊆ U := inter_subset_right
  refine ⟨W, ho, hw, s.project Y, ⟨hx,hp⟩,
    (s.restrict ho hw).isVector_project ((constantField_smooth hc _).mono inter_subset_left), ?_⟩
  rw [project, he, Screen.proj_eq _ v.property]

def projectForm (F : Field E M 0 q) : Field E M 0 q := fun p =>
  letI := tangent_finite I p
  (s.fibre p).projectForm q (F p)

def IsForm (b : Basis ι ℝ E) (F : Field E M 0 q) : Prop :=
  RegularOn b ∞ F U ∧ ∀ p ∈ U, s.projectForm F p = F p

theorem projectForm_value (F : Field E M 0 q) (p : M) (v : Fin q → TangentSpace I p) :
    value (s.projectForm F p) v = value (F p) ((s.fibre p).proj ∘ v) :=
  letI := tangent_finite I p
  (s.fibre p).value_projectForm _ _

theorem smooth_projectForm (hF : RegularOn b ∞ F U) : RegularOn b ∞ (s.projectForm F) U := by
  apply regular_of_values b s.isOpen
  intro W ho hw X hX
  refine (smooth_value (X := fun i => s.project (X i)) ho (regular_mono hF hw)
    (fun i => (s.restrict ho hw).smooth_project (hX i))).congr ?_
  exact fun p _ => s.projectForm_value _ _ _

theorem isForm_project (hF : RegularOn b ∞ F U) : s.IsForm b (s.projectForm F) :=
  ⟨s.smooth_projectForm hF, fun p hp =>
    letI := tangent_finite I p
    (s.validAt hp).projectForm_projectForm _⟩

theorem projectForm_on (F : Field E M 0 q) {v : Fin q → TangentSpace I p}
    (hv : ∀ i, v i ∈ (s.fibre p).plane) :
    value (s.projectForm F p) v = value (F p) v := by
  rw [s.projectForm_value]
  exact congrArg (value (F p)) (funext fun i => (s.fibre p).proj_eq (hv i))

theorem isForm_scalar (b : Basis ι ℝ E) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    s.IsForm b (scalar E f) :=
  ⟨smooth_scalar b s.isOpen hf, fun p _ =>
    letI := tangent_finite I p
    (s.fibre p).projectForm_scalar _⟩

theorem isForm_iff_extend (hF : RegularOn b ∞ F U) :
    s.IsForm b F ↔ ∀ (p : M) (hp : p ∈ U),
      letI := tangent_finite I p
      ∃ A : Tensor (s.fibre p).plane 0 q, (s.validAt hp).extend q A = F p := by
  constructor
  · intro h p hp
    letI := tangent_finite I p
    exact ⟨(s.fibre p).restrict q (F p), ((s.validAt hp).extend_restrict _).trans (h.2 p hp)⟩
  · intro h
    refine ⟨hF, fun p hp => ?_⟩
    letI := tangent_finite I p
    obtain ⟨A,hA⟩ := h p hp
    change (s.fibre p).projectForm q (F p) = F p
    rw [← hA, ← (s.validAt hp).extend_restrict, (s.validAt hp).restrict_extend]

/-- The pairing contracts every slot using the screen inverse. -/
def pair (F G : Field E M 0 q) (p : M) : ℝ :=
  metricPair (hg.flat p) 0 q (s.projectForm F p) (s.projectForm G p)

def normSq (F : Field E M 0 q) : M → ℝ := s.pair F F

theorem pair_restrict (hp : p ∈ U) (F G : Field E M 0 q) :
    letI := tangent_finite I p
    s.pair F G p = metricPair (s.validAt hp).screenFlat 0 q
      ((s.fibre p).restrict q (F p)) ((s.fibre p).restrict q (G p)) :=
  letI := tangent_finite I p
  (s.validAt hp).metricPair_restrict _ _

theorem smooth_pairing (hF : RegularOn b ∞ F U) (hG : RegularOn b ∞ G U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (s.pair F G) U :=
  smooth_metricPair_on hg s.isOpen (s.smooth_projectForm hF) (s.smooth_projectForm hG)

end ScreenField
end Curvature.Optical
