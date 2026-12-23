import Curvature.Recovery.Order.Quantities
import Curvature.Recovery.SignedData

/-!
# The null faces of a low slab and the quantities `𝓕_m`, `𝓔_m`

Definition `st:universal-order:setting` (2), the part on phases. A label `(σ,ω,h)` stands for the
level `u_σ(·,ω) = h` over a cut. Its generator is `ℓ = T + σ ∇u/|∇u|` and its measure is
`n dt dA_t`, which gives mass zero to every null set of times. The quantity `𝓕_m` is a supremum
over a chosen set of labels. It is zero for the empty set and on a single time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Angular (Sphere)
open Coarea (SignedPhase TemporalSlab sliceGradient)
open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (X)
open Strategy (Sign)

/-! ### Signed phases and their labels -/

section Phases

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M]

/-- The phases `u_σ` of a low slab, with `Tu_σ = -σ|du_σ|` and `|du_σ| > 0`, and a set of labels
`(σ,ω,h)`. -/
structure FaceFamily (I : ModelWithCorners ℝ E H) [ChartedSpace H M] (g : BilinearField I M)
    (t : M → ℝ) extends SignedPhases I g t where
  equation : ∀ σ θ p, mvfderiv I (fun q => u σ (q,θ)) p (normal I g t p) =
    -σ.val * Coarea.slope I g t (fun q => u σ (q,θ)) p
  labels : Set (Sign × Sphere × ℝ)

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M} {t : M → ℝ}

namespace SignedPhases

variable (Φ : SignedPhases I g t) (σ : Sign) (θ : Sphere) {κ : Type*} [Fintype κ]

/-- The generator `ℓ = T + σ ∇u_σ/|∇u_σ|`. -/
def generator (p : M) : TangentSpace I p := normal I g t p + σ.val • Φ.N σ p θ

/-- The gradient `∇_P f` along the sections of the levels, in the ambient tangent space. -/
def sectionGradient (f : M → ℝ) (p : M) : TangentSpace I p :=
  sliceGradient I g t f p - g p (sliceGradient I g t f p) (Φ.N σ p θ) • Φ.N σ p θ

/-- The length `|∇_P U|` of an array, with the squares summed over the entries. -/
def sectionLength (U : M → κ → ℝ) (p : M) : ℝ := arrayNorm fun b =>
  √(g p (Φ.sectionGradient σ θ (fun q => U q b) p) (Φ.sectionGradient σ θ (fun q => U q b) p))

/-- The derivatives `ℓU` of the entries along the generator. -/
def alongGenerator (U : M → κ → ℝ) (p : M) (b : κ) : ℝ :=
  mvfderiv I (fun q => U q b) p (Φ.generator σ θ p)

end SignedPhases

namespace FaceFamily

variable [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [IsManifold I ∞ M] {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
  (ht : SmoothScalar I t)

include h in
/-- The phases of a parametrix with a set of labels. -/
def ofParametrix {u : Sign → M × Sphere → ℝ}
    (U : ∀ σ : Sign, Strichartz.Phase I g t σ.val (u σ)) (Λ : Set (Sign × Sphere × ℝ)) :
    FaceFamily I g t where
  toSignedPhases := .ofParametrix U
  equation σ θ p := (U σ).equation h p θ
  labels := Λ

variable (Φ : FaceFamily I g t) (σ : Sign) (θ : Sphere)

include h in
/-- The phases are null and have the sign `σ`. -/
theorem phase : Strichartz.Phase I g t σ.val (Φ.u σ) :=
  .of_equation h (Φ.smooth σ) σ.property (fun p θ => Φ.positive σ θ p) fun p θ => Φ.equation σ θ p

include h ht in
/-- At a fixed angle the phase is a signed phase of the slab. -/
theorem signed : SignedPhase (V := V) I g J t P j σ.val fun q => Φ.u σ (q,θ) :=
  (Φ.phase h σ).fixed h ht θ

theorem fields (p : M) : (Φ.signed h ht σ θ).null.N p = σ.val • Φ.N σ p θ ∧
    (Φ.signed h ht σ θ).null.L p = Φ.generator σ θ p :=
  ((Φ.phase h σ).fixed_fields h ht θ p).2

include h ht in
/-- The spacetime differential is `du = σ|du| ⟨ℓ,·⟩`. -/
theorem differential (p : M) (v : TangentSpace I p) :
    mvfderiv I (fun q => Φ.u σ (q,θ)) p v =
      σ.val * Coarea.slope I g t (fun q => Φ.u σ (q,θ)) p * g p (Φ.generator σ θ p) v := by
  rw [← (Φ.fields h ht σ θ p).2]
  exact (Φ.signed h ht σ θ).differential p v

include h in
/-- The generator is null with `⟨T,ℓ⟩ = -1`, so it is future directed and `T` is transverse to
the faces. -/
theorem generator_null (p : M) : g p (Φ.generator σ θ p) (Φ.generator σ θ p) = 0 ∧
    g p (normal I g t p) (Φ.generator σ θ p) = -1 := by
  have hN := (Φ.phase h σ).N_unit p θ
  have hs : σ.val * σ.val = 1 := (Φ.phase h σ).sign_sq
  have hT : g p (normal I g t p) (normal I g t p) = -1 := h.unit p
  have h₁ : g p (normal I g t p) (Φ.N σ p θ) = 0 := by
    refine (map_smul (g p _) _ _).trans ?_
    rw [Dispersive.sliceGradient_perp h _ p,smul_zero]
  have h₂ : g p (Φ.N σ p θ) (normal I g t p) = 0 := (h.metric.symm p _ _).trans h₁
  have h₃ : g p (Φ.N σ p θ) (Φ.N σ p θ) = 1 := hN
  simp only [SignedPhases.generator,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hT,h₁,h₂,h₃]
  constructor
  · linear_combination hs
  · ring

/-- The length of the section gradient is the one of the null setting of the level. -/
theorem sectionGradient_eq (f : M → ℝ) (p : M) :
    Φ.sectionGradient σ θ f p = (Φ.signed h ht σ θ).null.angular f p := by
  have hs : σ.val * σ.val = 1 := (Φ.phase h σ).sign_sq
  rw [SignedPhases.sectionGradient,Coarea.NullSetting.angular,(Φ.fields h ht σ θ p).1,
    map_smul (g p _),smul_smul,smul_eq_mul,mul_right_comm,hs,one_mul]

end FaceFamily

end Phases

/-! ### Faces over a cut -/

section Time

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ} {P : J → Type*}
  [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
  [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]
  {j : ∀ r, P r → M} (h : Coarea.NullSetting (V := V) I g J t P j u)
  [MeasurableSpace M] [BorelSpace M]

/-- The area of a section is carried by its time. -/
theorem section_carrier {r : ℝ} (hr : r ∈ J.carrier) (c : ℝ) :
    ∀ᵐ p ∂h.sectionMeasure r c, t p = r := by
  have hm : MeasurableSet {p | t p = r} :=
    (isClosed_eq h.clock.continuous continuous_const).measurableSet
  rw [h.sectionMeasure_eq ⟨r,hr⟩]
  refine (ae_map_iff (h.section_embedding ⟨r,hr⟩ c).continuous.measurable.aemeasurable hm).mpr
    (.of_forall fun q => ?_)
  have hq : h.sectionInclusion ⟨r,hr⟩ c q ∈ h.sectionSet r c := by
    rw [← h.section_range ⟨r,hr⟩]
    exact mem_range_self q
  exact hq.1

end Time

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (hJ : Long J) (Φ : FaceFamily I g t) (K : ClosedCut J)
  (x : Sign × Sphere × ℝ) [MeasurableSpace M] [BorelSpace M] {κ : Type*} [Fintype κ]

namespace FramedSlab

/-- The measure `n dt dA_t` of the face with the label `x = (σ,ω,h)` over the cut, as a measure on
the slab. -/
def faceMeasure : Measure M :=
  ((Φ.signed (h.temporal hJ) C.clock x.1 x.2.1).face x.2.2).restrict (t ⁻¹' Icc K.left K.right)

/-- The area `dA_r` of the section `P_r` of a face. -/
def sectionArea (r : ℝ) : Measure M :=
  (Φ.signed (h.temporal hJ) C.clock x.1 x.2.1).sectionArea r x.2.2

/-- The two face norms `‖∇_P U‖_{L²(ν)} + ‖ℓU‖_{L²(ν)}` of an array. -/
def faceFlux (U : M → κ → ℝ) : ℝ≥0∞ :=
  eLpNorm (Φ.sectionLength x.1 x.2.1 U) 2 (h.faceMeasure hJ Φ K x) +
    eLpNorm (fun p => arrayNorm (Φ.alongGenerator x.1 x.2.1 U p)) 2 (h.faceMeasure hJ Φ K x)

/-- `𝓕_m`, the supremum over the faces of the family of the two norms of `d^(m+1) B`. -/
def sizeF (B : Cartan.Potential I M) (m : ℕ) : ℝ≥0∞ :=
  ⨆ x ∈ Φ.labels, h.faceFlux hJ Φ K x (jet C (m + 1) (matrices B.B))

/-- `𝓔_m`, the energies of `d^(m+1) B` on the leaves of the cut and `𝓕_m`. -/
def sizeE (B : Cartan.Potential I M) (m : ℕ) : ℝ≥0∞ :=
  (⨆ s : K.interval, ((h.over K).slice 2 (jet C (m + 2) (matrices B.B)) s +
    (h.over K).slice 2 (time C (jet C (m + 1) (matrices B.B))) s)) + h.sizeF hJ Φ K B m

variable {Φ}

omit [BorelSpace M] in
theorem sizeF_le (B : Cartan.Potential I M) (m : ℕ) : h.sizeF hJ Φ K B m ≤ h.sizeE hJ Φ K B m :=
  le_add_self

omit [BorelSpace M] in
/-- The supremum over an empty family is zero. -/
theorem sizeF_empty (hΦ : Φ.labels = ∅) (B : Cartan.Potential I M) (m : ℕ) :
    h.sizeF hJ Φ K B m = 0 := by simp [sizeF,hΦ]

omit [BorelSpace M] in
theorem faceFlux_le {x} (hx : x ∈ Φ.labels) (B : Cartan.Potential I M) (m : ℕ) :
    h.faceFlux hJ Φ K x (jet C (m + 1) (matrices B.B)) ≤ h.sizeF hJ Φ K B m :=
  le_iSup₂ (f := fun x (_ : x ∈ Φ.labels) => h.faceFlux hJ Φ K x (jet C (m + 1) (matrices B.B)))
    x hx

variable (Φ)

/-- The face measure is carried by the points of the level over the cut. -/
theorem face_carrier : ∀ᵐ p ∂h.faceMeasure hJ Φ K x,
    Φ.u x.1 (p,x.2.1) = x.2.2 ∧ t p ∈ Icc K.left K.right :=
  (ae_restrict_of_ae ((Φ.signed (h.temporal hJ) C.clock x.1 x.2.1).face_level x.2.2)).and
    (ae_restrict_mem (C.clock.mdifferentiable.continuous.measurable measurableSet_Icc))

variable [SecondCountableTopology M]

/-- The disintegration `dν = n dt dA_t` over the cut. -/
theorem lintegral_faceMeasure {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂h.faceMeasure hJ Φ K x = ∫⁻ r in Icc K.left K.right,
      ∫⁻ p, F p * ENNReal.ofReal (lapse I g t p) ∂h.sectionArea hJ Φ x r := by
  let S := Φ.signed (h.temporal hJ) C.clock x.1 x.2.1
  have hA : MeasurableSet (t ⁻¹' Icc K.left K.right) :=
    C.clock.mdifferentiable.continuous.measurable measurableSet_Icc
  refine (lintegral_indicator hA F).symm.trans ((S.lintegral_face x.2.2 (hF.indicator hA)).trans ?_)
  have he : ∀ r ∈ J.carrier, (∫⁻ p, (t ⁻¹' Icc K.left K.right).indicator F p *
      ENNReal.ofReal (lapse I g t p) ∂S.sectionArea r x.2.2) =
      (Icc K.left K.right).indicator (fun r => ∫⁻ p, F p * ENNReal.ofReal (lapse I g t p)
        ∂h.sectionArea hJ Φ x r) r := fun r hr => by
    have hc := section_carrier S.null hr (-x.1.val * x.2.2)
    by_cases hK : r ∈ Icc K.left K.right
    · rw [indicator_of_mem hK]
      refine lintegral_congr_ae (hc.mono fun p hp => ?_)
      have hq : p ∈ t ⁻¹' Icc K.left K.right := by
        rw [mem_preimage,hp]
        exact hK
      exact congrArg (· * _) (indicator_of_mem hq F)
    · rw [indicator_of_notMem hK]
      refine (lintegral_congr_ae (g := 0) (hc.mono fun p hp => ?_)).trans lintegral_zero
      have hn := indicator_of_notMem (show p ∉ t ⁻¹' Icc K.left K.right from fun hq =>
        hK (hp ▸ hq)) F
      exact (congrArg (· * _) hn).trans (zero_mul _)
  refine (setLIntegral_congr_fun J.connected.measurableSet he).trans ?_
  rw [setLIntegral_indicator measurableSet_Icc,inter_eq_self_of_subset_left K.subset]

/-- Every null set of times has mass zero on every face. -/
theorem face_null {A : Set ℝ} (hA : volume A = 0) : h.faceMeasure hJ Φ K x (t ⁻¹' A) = 0 := by
  let S := Φ.signed (h.temporal hJ) C.clock x.1 x.2.1
  let B := toMeasurable volume A
  have hB : MeasurableSet (t ⁻¹' B) :=
    C.clock.mdifferentiable.continuous.measurable (measurableSet_toMeasurable _ _)
  refine measure_mono_null (preimage_mono (subset_toMeasurable volume A)) ?_
  rw [← lintegral_indicator_one hB,h.lintegral_faceMeasure hJ Φ K x (measurable_one.indicator hB)]
  have h₀ : ∀ᵐ r, r ∉ B := measure_eq_zero_iff_ae_notMem.mp ((measure_toMeasurable A).trans hA)
  refine (setLIntegral_congr_fun_ae measurableSet_Icc (g := 0) ?_).trans lintegral_zero
  filter_upwards [h₀] with r hr hK
  refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
  refine (section_carrier S.null (K.subset hK) (-x.1.val * x.2.2)).mono fun p hp => ?_
  have hn := indicator_of_notMem (show p ∉ t ⁻¹' B from fun hq => hr (hp ▸ hq)) (1 : M → ℝ≥0∞)
  exact (congrArg (· * _) hn).trans (zero_mul _)

/-- The faces over a single time have measure zero. -/
theorem face_point (s : J) : h.faceMeasure hJ Φ (.point s) x = 0 := by
  refine Measure.measure_univ_eq_zero.mp ?_
  have he := h.face_null hJ Φ (.point s) x (A := Icc s.val s.val) (by simp)
  refine le_antisymm ((measure_mono_ae ?_).trans he.le) zero_le
  exact (h.face_carrier hJ Φ (.point s) x).mono fun p hp _ => hp.2

/-- On a single time `𝓕_m` vanishes. -/
theorem sizeF_point (s : J) (B : Cartan.Potential I M) (m : ℕ) :
    h.sizeF hJ Φ (.point s) B m = 0 := by
  simp [sizeF,faceFlux,h.face_point hJ Φ]

end FramedSlab

end Curvature.Recovery
