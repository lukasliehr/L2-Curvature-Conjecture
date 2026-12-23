import Curvature.Atoms.Setting.Family
import Curvature.Atoms.Setting.Measures
import Curvature.Atoms.Sheet.Measure
import Curvature.Connection.Entries.Rotation
import Curvature.Dispersive.Phase.Slab
import Curvature.Strichartz.Parametrix.Joint
import Curvature.Strichartz.Parametrix.Operators
import Curvature.Strichartz.Parametrix.Pair

/-!
# The setting of the parametrix estimates

Definition `st:strichartz:setting`. On a framed maximal slab the derivatives of real and complex
scalars are taken along the adapted frame, and the arrays carry their Euclidean lengths. A phase of
sign `σ` has the frame derivatives `q₀ = -σ b⁻¹` and `q_j = b⁻¹ N_j`, its levels are embedded null
faces with boundary in the two caps, and the sections are embedded surfaces of the leaves.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Strichartz

open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

section Frame

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : BilinearField I M}
    {t : M → ℝ} (C : Connection.Setting I g t)

/-- The frame derivative `∂_α φ = e_α φ` of a real or complex scalar. -/
def partialD (φ : M → F) (α : Fin 4) (p : M) : F := mvfderiv I φ p (C.e α p)

/-- The array `∂φ = (e_i φ)`. -/
def spatialD (φ : M → F) (p : M) : PiLp 2 fun _ : Fin 3 => F :=
  WithLp.toLp 2 fun i => partialD C φ i.succ p

/-- The array of all four frame derivatives. -/
def fullD (φ : M → F) (p : M) : PiLp 2 fun _ : Fin 4 => F :=
  WithLp.toLp 2 fun α => partialD C φ α p

/-- The array `∂²φ = (e_i(e_k φ))`. -/
def secondD (φ : M → F) (p : M) : PiLp 2 fun _ : Fin 3 × Fin 3 => F :=
  WithLp.toLp 2 fun a => partialD C (partialD C φ a.2.succ) a.1.succ p

/-- The wave operator acts on the two real components of a complex scalar. -/
def boxD (φ : M → ℂ) (p : M) : ℂ := ⟨C.box (fun q => (φ q).re) p,C.box (fun q => (φ q).im) p⟩

theorem partialD_real (φ : M → ℝ) (α : Fin 4) : partialD C φ α = Connection.D I (C.e α) φ := rfl

/-- Derivatives of complex scalars act on the two real components. -/
theorem partialD_parts {φ : M → ℂ} {p : M} (hφ : MDifferentiableAt I 𝓘(ℝ,ℂ) φ p) (α : Fin 4) :
    (partialD C φ α p).re = Connection.D I (C.e α) (fun q => (φ q).re) p ∧
      (partialD C φ α p).im = Connection.D I (C.e α) (fun q => (φ q).im) p := by
  have h (L : ℂ →L[ℝ] ℝ) : mvfderiv I (L ∘ φ) p (C.e α p) = L (mvfderiv I φ p (C.e α p)) := by
    have hL : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) L (φ p) L := L.hasMFDerivAt
    have hc := hL.comp p hφ.hasMFDerivAt
    exact DFunLike.congr_fun hc.mfderiv (C.e α p)
  exact ⟨(h Complex.reCLM).symm,(h Complex.imCLM).symm⟩

omit [NormedSpace ℝ F] in
/-- The length of a finite array is the square root of the sum of the squares. -/
theorem array_norm {ι : Type*} [Fintype ι] (G : PiLp 2 fun _ : ι => F) :
    ‖G‖ = √(∑ i, ‖G i‖ ^ 2) := PiLp.norm_eq_of_L2 G

/-- The connection coefficients `Γ^l_{ik}` of the leaves. -/
def Gamma (i k l : Fin 3) (p : M) : ℝ := C.r i p l k

/-- `∇_{e_i} e_k = Σ_l Γ^l_{ik} e_l` on every leaf. -/
theorem Gamma_connection {K N : Type*} [TopologicalSpace K] [TopologicalSpace N]
    [ChartedSpace K N] {J : ModelWithCorners ℝ X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Connection.Level I J t s j) (p : N) (i k : Fin 3) :
    (C.spatial L).vectorDerivative (C.leafE J j k) p (C.leafE J j i p) =
      ∑ l : Fin 3, Gamma C i k l (j p) • C.leafE J j l p := C.leafDerivative_frame L p i k

end Frame

namespace Phase

section Generic

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} {σ : ℝ} {u : M × Sphere → ℝ}
    (U : Phase I g t σ u) (C : Connection.Setting I g t)

/-- The components `N_j = g(N,e_j)`. -/
def component (i : Fin 3) (p : M) (θ : Sphere) : ℝ := g p (U.N p θ) (C.e i.succ p)

variable (h : Coarea.TemporalSlab (V := V) I g J t P j)
include h

/-- `q₀ = -σ b⁻¹`. -/
theorem frame_time (p : M) (θ : Sphere) : frameD C u 0 (p,θ) = -σ * (U.b p θ)⁻¹ := by
  rw [← U.deriv_time h]
  exact congrArg (mvfderiv I (fun q => u (q,θ)) p) (C.first p)

/-- `q_j = b⁻¹ N_j`. -/
theorem frame_space (i : Fin 3) (p : M) (θ : Sphere) :
    frameD C u i.succ (p,θ) = (U.b p θ)⁻¹ * U.component C i p θ :=
  U.deriv_spatial h (C.e_clock i p)

/-- The components of the unit normal have square sum one. -/
theorem component_sum (p : M) (θ : Sphere) : ∑ i, U.component C i p θ ^ 2 = 1 := by
  have hn : g p (C.e 0 p) (U.N p θ) = 0 := by
    rw [C.e_zero]
    exact (Dispersive.time_perp_iff h p _).mpr (U.N_tangent h p θ)
  have hz : g p (U.N p θ) (C.e 0 p) = 0 := (h.metric.symm p _ _).trans hn
  have he := congrArg (g p (U.N p θ)) (C.decompose p (U.N p θ))
  rw [U.N_unit,map_sum,Fin.sum_univ_succ,hz,mul_zero,zero_smul,map_zero,zero_add] at he
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Connection.sign_succ,one_mul,smul_eq_mul,sq]
  rfl

theorem component_le (i : Fin 3) (p : M) (θ : Sphere) : |U.component C i p θ| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.mpr ?_
  rw [← sq,← U.component_sum C h p θ]
  exact Finset.single_le_sum (f := fun i => U.component C i p θ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- `|q_j| ≤ b⁻¹`. -/
theorem frame_space_le (i : Fin 3) (p : M) (θ : Sphere) :
    |frameD C u i.succ (p,θ)| ≤ (U.b p θ)⁻¹ := by
  have hb := inv_pos.mpr (U.b_pos p θ)
  rw [U.frame_space C h,abs_mul,abs_of_pos hb]
  exact mul_le_of_le_one_right hb.le (U.component_le C h i p θ)

end Generic

end Phase

section Slab

universe w

variable {M : Type w} {F : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup F] {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)

attribute [local instance] Atoms.FramedSlab.countable

/-- The norm of `L^p(𝓜)` for `d𝓜 = n dt dμ_t`. -/
def spaceNorm (p : ℝ≥0∞) (G : M → F) : ℝ≥0∞ := eLpNorm G p h.slab.spaceVolume

/-- The norm of `L^p(Σ_s)` for the leaf volume. -/
def leafNorm (p : ℝ≥0∞) (s : J) (G : M → F) : ℝ≥0∞ :=
  eLpNorm (fun x : Leaf J t s => G x.val) p (h.slab.volume s)

/-- The norm of `L^q_t L^p(Σ_t)`. -/
def mixedNorm (q p : ℝ≥0∞) (G : M → F) : ℝ≥0∞ := h.mixed q p fun x => ‖G x‖ₑ

/-- The inner norm of a Borel map is a Borel function of the time, and equals the norm on
each leaf. -/
theorem mixedNorm_inner [MeasurableSpace F] [OpensMeasurableSpace F] {G : M → F} (hG : Measurable G)
    (p : ℝ≥0∞) : Measurable (fun s => eLpNorm (fun x => ‖G x‖ₑ) p (h.slab.slab.slice
        (EuclideanSpace.basisFun (Fin 3) ℝ) s)) ∧
      ∀ s : J, eLpNorm (fun x => ‖G x‖ₑ) p (h.slab.slab.slice
        (EuclideanSpace.basisFun (Fin 3) ℝ) s.val) = leafNorm h p s G := by
  obtain ⟨h₁,h₂⟩ := h.inner_norm hG.enorm p
  exact ⟨h₁,fun s => (h₂ s).trans (eLpNorm_enorm _)⟩

namespace Phase

variable {σ : ℝ} {u : M × Sphere → ℝ} (U : Phase A₄ g t σ u)

include h U in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- At a fixed angle the phase is a signed phase on the slab. -/
theorem slab (θ : Sphere) : Coarea.SignedPhase (V := X) A₄ g J t (Leaf J t) (inclusion J t) σ
    (fun q => u (q,θ)) := U.fixed h.slab.slab h.slab.clock θ

/-- The area `dA` of the section at time `s`, as a measure on the slab. -/
def sectionArea (θ : Sphere) (s v : ℝ) : Measure M := (U.slab h θ).sectionArea s v

/-- The measure `n ds dA` of the face `u(·,θ) = v`, as a measure on the slab. -/
def faceMeasure (θ : Sphere) (v : ℝ) : Measure M := (U.slab h θ).face v

/-- The face measure is the time integral of the areas with the lapse as density. -/
theorem faceMeasure_integral (θ : Sphere) (v : ℝ) {G : M → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G p ∂U.faceMeasure h θ v) =
      ∫⁻ s in Icc a b, ∫⁻ p, G p * ENNReal.ofReal (lapse A₄ g t p) ∂U.sectionArea h θ s v := by
  rw [← h.slab.interval]
  exact (U.slab h θ).lintegral_face v hG

include h U in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The sections are embedded surfaces of the leaves. -/
theorem section_embedded (θ : Sphere) (s : J) (v : ℝ) :
    IsEmbeddedSlice (V := X) ℝ (EuclideanSpace ℝ (Fin 2)) {x : Leaf J t s | u (x.val,θ) = v} := by
  have he : {x : Leaf J t s | u (x.val,θ) = v} =
      (U.slab h θ).null.sectionDomain s (-σ * v) := by
    ext x
    refine Iff.trans ?_ (mem_univ x |> fun hx => (and_iff_right hx).symm)
    exact Set.ext_iff.mp ((U.slab h θ).level v) x.val
  rw [he]
  exact (U.slab h θ).null.embedded s (-σ * v)

/-- The levels are embedded null faces with boundary in the two caps, generator `ℓ` and
measure `n ds dA`. -/
theorem level_face [T2Space M] (θ : Sphere) (v : ℝ) : ∃ F : Atoms.Face.{w,w} g J t b,
    F.birth.val = a ∧ range F.j = {p | u (p,θ) = v} ∧ (∀ q, F.face.L q = U.ell (F.j q) θ) ∧
      F.face.faceMeasure.map F.j = U.faceMeasure h θ v := by
  let s := U.slab h θ
  letI := (s.null.faceAtlas (-σ * v)).charted
  letI := (s.null.faceAtlas (-σ * v)).manifold
  letI := Coarea.sheet_countable (Coarea.oriented σ fun q => u (q,θ)) (-σ * v)
  have ha : a ∈ J.carrier := h.slab.interval ▸ left_mem_Icc.mpr h.slab.lt.le
  refine ⟨⟨⟨a,ha⟩,h.slab.lt,_,_,s.null.nullFace s.optical h.slab.atlas h.slab.lt h.slab.interval
    (-σ * v)⟩,rfl,?_,fun q => ?_,?_⟩
  · ext p
    exact ⟨fun ⟨q,hq⟩ => hq ▸ (s.level v).ge q.property,fun hp => ⟨⟨p,(s.level v).le hp⟩,rfl⟩⟩
  · exact (s.null.nullFace_L s.optical h.slab.atlas h.slab.lt h.slab.interval (-σ * v) q).trans
      (U.fixed_fields h.slab.slab h.slab.clock θ q.val).2.2
  · exact congrArg (Measure.map _) (s.null.nullFace_measure s.optical h.slab.atlas h.slab.lt
      h.slab.interval (-σ * v))

end Phase

/-- The operator `S = A₁`. -/
def wave (u : M × Sphere → ℝ) (f : Sobolev.Domain 3 → ℂ) : M → ℂ :=
  Restart.Completed.Annular.phaseIntegral u (fun _ => 1) f

end Slab
end Curvature.Strichartz
