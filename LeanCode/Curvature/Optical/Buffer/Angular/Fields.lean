import Curvature.Exterior.Envelope
import Curvature.Optical.Buffer.Angular.Reflect
import Curvature.Optical.Buffer.FaceSuprema
import Curvature.Optical.Buffer.Geometry
import Curvature.Optical.Buffer.PreparedExterior
import Curvature.Optical.PhaseSlab.ScreenFields

/-!
# Fields for the global angular estimates, `st:fd115-1:fields`

The norm `X_ω(F;U)`, the square-sum lengths of arrays, the map `J_ω z = W[P_ω z] + (ω·z)N` with its
array in the prepared frame, the compact sets of the buffer at chart constant two, and the envelope
`E_R = e_j+η²R^{-1/2}` with witness `C_e = K_e+√2`. The common input satisfies all size tests, the
buffer has comparison two, and the optical chart of a face is the signed chart of `U₋ = -u` on the
level `-v` after the reflection of the labels.
-/

open MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Exterior (enlargedEnvelope)
open Initial.CapArea (project)
open Metric (closedBall)
open PhaseSlab (normalD normalJ planeBasis)
open Sharp (X)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- `X_ω(F;U) = sup_v ‖1_UF‖_{L²(H_{v,ω},dt dA_t)} + sup_{t,v} ‖1_UF‖_{L²(P_{t,v,ω},dA_t)}`. -/
def faceSectionNorm (θ : Sphere) (F : ℝ × Space → ℝ≥0∞) (U : Set (ℝ × Space)) : ℝ≥0∞ :=
  B.ownNorm 2 θ (U.indicator F) + B.secNorm 2 θ (U.indicator F)

/-- The pointwise supremum over the slab. -/
def slabSup (F : ℝ × Space → ℝ) : ℝ≥0∞ :=
  ⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ENNReal.ofReal (F p)

/-- The square-sum length `(Σ_i|Y_i|²)^{1/2}` of a finite array of slice vectors. The indices stand
for Cartesian, frame and round orthonormal components. -/
def arrayLength (p : ℝ × Space) {ι : Type*} [Fintype ι] (Y : ι → Space) : ℝ :=
  √(∑ i, B.slab.slice p (Y i) (Y i))

/-- The column `J_ωe_k` for the Cartesian basis of ℝ³. -/
def normalColumn (θ : Sphere) (k : Fin 3) (p : ℝ × Space) : Space :=
  normalJ B.phase p θ (EuclideanSpace.single k 1)

/-- The entry `g(J_ωe_k,E_i)` of the array `(J_ω)_fr`. -/
def frameEntry (F : SliceFrame B.slab) (θ : Sphere) (i k : Fin 3) (p : ℝ × Space) : ℝ :=
  B.slab.slice p (B.normalColumn θ k p) (F.E i p)

/-- The entry `χ(E_i,E_j)` of the array `χ_fr`. -/
def shearEntry (F : SliceFrame B.slab) (θ : Sphere) (i j : Fin 3) (p : ℝ × Space) : ℝ :=
  (B.phase.jet p θ).chi ((0:ℝ),F.E i p) ((0:ℝ),F.E j p)

/-- `|J_ω|`. -/
def lengthJ (θ : Sphere) (p : ℝ × Space) : ℝ := B.arrayLength p fun k => B.normalColumn θ k p

/-- `|∇(J_ω)_fr|`. -/
def slopeJ (F : SliceFrame B.slab) (θ : Sphere) (p : ℝ × Space) : ℝ :=
  B.arrayLength p fun i : Fin 3 × Fin 3 => B.slab.grad p (B.frameEntry F θ i.1 i.2)

/-- `|d_ωJ|`, over a round orthonormal and the Cartesian basis. -/
def turnJ (θ : Sphere) (p : ℝ × Space) : ℝ :=
  B.arrayLength p fun i : Fin 2 × Fin 3 =>
    angularD (fun ν => B.normalColumn ν i.2 p) θ (planeBasis θ i.1)

/-- `|∇χ_fr|`. -/
def slopeChi (F : SliceFrame B.slab) (θ : Sphere) (p : ℝ × Space) : ℝ :=
  B.arrayLength p fun i : Fin 3 × Fin 3 => B.slab.grad p (B.shearEntry F θ i.1 i.2)

/-- Bounds on all sections control `X_ω(F;U)` with a factor two. -/
theorem faceSectionNorm_le {θ : Sphere} {F : ℝ × Space → ℝ≥0∞} {U : Set (ℝ × Space)} {C : ℝ≥0∞}
    (hU : MeasurableSet U) (hs : U ⊆ Icc 0 S ×ˢ univ)
    (hF : ContinuousOn F (Icc 0 S ×ˢ (univ : Set Space)))
    (h : ∀ v, ∀ t ∈ Icc 0 S, eLpNorm (fun x => U.indicator F (t,x)) 2
      (PhaseSlab.sectionArea B.phase t v θ) ≤ C) : B.faceSectionNorm θ F U ≤ 2*C := by
  have h₁ : B.secNorm 2 θ (U.indicator F) ≤ C := iSup₂_le fun t ht => iSup_le fun v => h v t ht
  have h₂ := B.face_norm (θ := θ) (.inl rfl) hU hs
    (continuousOn_iff_continuous_restrict.mp hF).measurable
  exact (add_le_add (h₂.trans h₁) h₁).trans_eq (two_mul C).symm

theorem normalColumn_apply (θ : Sphere) (k : Fin 3) (p : ℝ × Space) : B.normalColumn θ k p =
    B.dN p θ (project θ (EuclideanSpace.single k 1)) +
      ⟪(θ : Space),EuclideanSpace.single k 1⟫ • B.N p θ := rfl

theorem arrayLength_nonneg (p : ℝ × Space) {ι : Type*} [Fintype ι] (Y : ι → Space) :
    0 ≤ B.arrayLength p Y := Real.sqrt_nonneg _

theorem arrayLength_sq {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) {ι : Type*} [Fintype ι]
    (Y : ι → Space) : B.arrayLength p Y ^ 2 = ∑ i, B.slab.slice p (Y i) (Y i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => by
    rcases eq_or_ne (Y i) 0 with h | h
    · rw [h,map_zero]
    · exact (PhaseSlab.slice_pos B.slab hp h).le)

end BufferSlab

/-- The envelope witness `C_e = K_e+√2`. -/
def AngularChoices.envelopeConst {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Initial.Annulus.Parameters A} (P : AngularChoices p) :
    ℝ := P.par.K + √2

/-- The radius `r₂` of the cap test is the outer radius of the buffer with chart constant two. -/
theorem AngularChoices.supportRadius_eq {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Initial.Annulus.Parameters A} (P : AngularChoices p) :
    P.supportRadius = radiusTwo 2 P.par.Λ P.R := by
  simp only [supportRadius,opticalRatio,radiusTwo,BufferSlab.outerRadius,BufferSlab.innerRadius]
  ring

namespace AngularPrefix

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
    (D : AngularPrefix P S h η)

/-- `K = [0,S] × B_{3R_*}`. -/
def compact (_ : AngularPrefix P S h η) : Set (ℝ × Space) := Icc 0 S ×ˢ closedBall 0 (3*P.R)

/-- `K₂ = [0,S] × B_{r₂}` for the buffer with chart constant two. -/
def outerCompact (_ : AngularPrefix P S h η) : Set (ℝ × Space) :=
  Icc 0 S ×ˢ closedBall 0 (radiusTwo 2 P.par.Λ P.R)

include D in
/-- `r₂+√Λt < r₀` for `t ≤ 1`, so a ray which meets `B_{r₂}` at the time t starts in the ball of the
angular cap test. -/
theorem start_lt_capRadius {t : ℝ} (ht : t ∈ Icc 0 S) :
    radiusTwo 2 P.par.Λ P.R + √P.par.Λ*t < P.capRadius := by
  have hs : 1 ≤ √P.par.Λ := Real.one_le_sqrt.mpr D.buffer.one_le_Λ
  have hr : 0 < P.supportRadius := P.supportRadius_eq ▸ D.buffer.input.radii_order.2.2.2
  have h₁ : √P.par.Λ*t ≤ √P.par.Λ :=
    mul_le_of_le_one_right (Real.sqrt_nonneg _) (ht.2.trans D.time.2)
  rw [← P.supportRadius_eq,AngularChoices.capRadius,AngularChoices.labelRadius,
    AngularChoices.opticalRatio]
  nlinarith [mul_le_mul hs hs zero_le_one (Real.sqrt_nonneg _),
    mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hs hs)) (add_pos hr
      (zero_lt_one.trans_le hs)).le]

/-- The angular radius `c_F` of the buffer. -/
def turnRadius (_ : AngularPrefix P S h η) : ℝ := BufferSlab.angleConst 2 P.par.Λ P.I₀ (3*P.R)

/-- The envelope `E_R = e_j+η²R^{-1/2}` at `R = 2^j`. -/
def envelope : ℕ → ℝ := enlargedEnvelope η D.buffer.e

/-- The facts which `st:fd115-1:fields` takes from the common input. The size tests, the seed also
at cap size zero, the comparison two of the buffer, the bound of the envelope, and the signed chart
on every face. -/
theorem fields :
    (η ∈ Ioc (0:ℝ) 1 ∧ h ∈ Icc 0 (min (P.Kb*η) (1/1000)) ∧ D.buffer.cap.d.η.toReal ≤ η ∧
      D.buffer.cap.d.η.toReal ≤ min p.η₁ P.seed.threshold) ∧
    ((∀ (x : Space) (θ : Sphere), -D.broad.seed (x,-θ) = D.buffer.u (0,x,θ)) ∧
      (D.buffer.cap.d.η.toReal = 0 → ∀ (x : Space) (θ : Sphere),
        D.buffer.u (0,x,θ) = ⟪x,θ.val⟫)) ∧
    (∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere), D.buffer.b (t,x) θ ∈ Icc (1/2:ℝ) 2 ∧
      ‖D.buffer.db (t,x) θ‖ ≤ 2 ∧
      (∀ v : planeAt θ, ‖v‖^2/2 ≤ D.buffer.G (t,x) θ v v ∧ D.buffer.G (t,x) θ v v ≤ 2*‖v‖^2) ∧
      ∀ ν : Sphere, D.buffer.slab.length (t,x) (D.buffer.N (t,x) θ - D.buffer.N (t,x) ν) ≤
        2*‖(θ:Space) - ν‖) ∧
    (∃ H : Memℓp D.envelope 2,
      ‖(⟨D.envelope,H⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ P.envelopeConst*η) ∧
    ∀ (f : Face) (e : planeAt f.θ) (he : ‖e‖ = 1), ∀ t ∈ Icc 0 S, ∀ y : X,
      f.chart D.buffer.toBufferSlab (t,y) = ((D.signed f).direction e he).point (t,-y) := by
  have hC := D.buffer.charts
  have hK : 0 ≤ P.par.K := zero_le_one.trans P.par.size
  refine ⟨⟨D.size,D.chart,D.capSize.trans (min_le_right _ _),
    D.capSize.trans ((min_le_left _ _).trans P.threshold_le)⟩,⟨fun x θ => ?_,fun hz x θ =>
      (D.buffer.size_zero hz x).2.2 θ⟩,fun t ht x θ => ⟨?_,hC.db_le t ht x θ,fun v => ⟨?_,
        hC.G_upper t ht x θ v⟩,hC.chord t ht x θ⟩,?_,fun f e he t ht y =>
          (D.signed f).chart_eq e he ht y⟩
  · rw [D.seed,neg_neg,neg_neg]
    exact (D.buffer.seed₀ x θ).symm
  · have hb := hC.b_mem t ht x θ
    rwa [show (2:ℝ)⁻¹ = 1/2 by norm_num] at hb
  · refine (le_of_eq ?_).trans (hC.G_lower t ht x θ v)
    ring
  · obtain ⟨H,hH⟩ := Exterior.envelope hK D.size.1.le D.buffer.exterior.square
    refine ⟨H,hH.trans ?_⟩
    rw [AngularChoices.envelopeConst,add_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [sq]
    exact mul_le_of_le_one_left D.size.1.le D.size.2

end AngularPrefix

end Curvature.Optical.Buffer
