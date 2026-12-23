import Curvature.Aggregation.CompactEstimates.TensorSlots

/-!
# Caps on the time faces

For the endpoint part of Lemma `st:fd140-2:compact-estimates`. A spatial tensor symbol on the
cylinder of the cutoff, whose lengths on the sections of the slice `Σ_t` have the `L²(dA_t)` norm at
most `e M`, has caps of size at most `2π M √Λ W(k)` in `L²(dμ_t)` by Lemma
`st:fd137-2:absolute-caps`. For `∇f` the normal record gives `M = K_b`. The caps of the scalar `f`
at the times `0, S` are at most `K_b W(k)`. By the Cauchy--Schwarz inequality the products of two
caps with the bounds `W(k) M` and `W(l) M'` have the `L¹(dμ_t)` norm at most `D_k D_l E M M'`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Aggregation.CompactEndpoints

open Angular (Space Sphere)
open CapInputs
open CapTransfer (absolute_caps complexify complexify_length)
open CompactEstimates (CylinderTensor realArray realArray_borel slopeTensor slope_cylinder
  slope_length)
open CompactNormal (single single_cap single_continuous slice_measure slice_norm symbol_cylinder)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ} {G : ChartedSlab S Kg}

/-- The volume of the slice `Σ_t` as a measure on the slab. -/
abbrev sliceFace (G : ChartedSlab S Kg) (t : ℝ) : Measure Event :=
  (PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)

section Caps

variable {κ : GeometryConstants} (P : GeometryPair κ G) (e : SliceFrame G.slab) {t : ℝ}
    (ht : t ∈ Icc 0 S)
include ht

/-- The caps of a tensor symbol with bounded lengths on the sections. -/
theorem tensor_cap (m : Fin 2) (k : ℕ) {r : ℕ} {T : Event → Sphere → Space [×r]→L[ℝ] ℝ}
    (hT : CylinderTensor P T) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ z, ∀ θ ∈ P.B m, eLpNorm (fun x => Canonical.len G.slab (t,x) (T (t,x) θ)) 2
      (G.area t z θ) ≤ ENNReal.ofReal (P.symbol.e * M)) :
    eLpNorm (P.A m e 1 k (realArray e T)) 2 (sliceFace G t) ≤
      ENNReal.ofReal (P.W m k * (2 * π * M * √P.spectral.Λ)) := by
  have h₁ (v : Fin r → Space) : ContinuousOn
      (fun p : Space × Sphere => complexify (T (t,p.1) p.2) v) (univ ×ˢ P.B m) := by
    obtain ⟨f,hf,h'⟩ := hT.joint v
    refine Complex.continuous_ofReal.comp_continuousOn (((PhaseSlab.joint_continuousOn hf).comp
      (f := fun p : Space × Sphere => (((t,p.1) : Event),p.2))
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
          fun p _ => ⟨⟨ht,mem_univ _⟩,mem_univ _⟩).congr fun p _ => h' (t,p.1) ht p.2)
  obtain ⟨h₂,h₃⟩ := absolute_caps P m e k ht (mul_nonneg P.symbol.e_pos.le hM)
    (T := fun q θ => complexify (T q θ)) h₁ fun z θ hθ =>
      (congrArg (fun F : Space → ℝ => eLpNorm F 2 (G.area t z θ))
        (funext fun x => complexify_length (t,x) ht _)).trans_le (hs z θ hθ)
  rw [slice_norm]
  refine h₂.trans (ENNReal.ofReal_le_ofReal (h₃.trans_eq ?_))
  rw [ScalarPair.W]
  ring

/-- The product of a cap at the first angle and a cap at the second angle in `L¹(dμ_t)`. -/
theorem cap_product {r r' : ℕ} {Y : Event → Sphere → Slots r} {Y' : Event → Sphere → Slots r'}
    (hY : JointBorel S Y) (hY' : JointBorel S Y') {M M' : ℝ} (hM : 0 ≤ M)
    (h : ∀ k, eLpNorm (P.A 0 e 1 k Y) 2 (sliceFace G t) ≤ ENNReal.ofReal (P.W 0 k * M))
    (h' : ∀ l, eLpNorm (P.A 1 e 1 l Y') 2 (sliceFace G t) ≤ ENNReal.ofReal (P.W 1 l * M'))
    (k l : ℕ) : ∫⁻ q, ‖P.A 0 e 1 k Y q‖ₑ * ‖P.A 1 e 1 l Y' q‖ₑ ∂sliceFace G t ≤
      ENNReal.ofReal (P.D k * P.D l * P.E * (M * M')) := by
  have hμ := slice_measure P ht
  have a₁ := CapTransfer.cap_length_measurable P e hμ.mem 0 1 k (hY.on_cap P.toScalarPair 0)
  have a₂ := CapTransfer.cap_length_measurable P e hμ.mem 1 1 l (hY'.on_cap P.toScalarPair 1)
  have h22 : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  calc _ = eLpNorm (fun q => ‖P.A 0 e 1 k Y q‖ₑ * ‖P.A 1 e 1 l Y' q‖ₑ) 1 (sliceFace G t) := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        rfl
    _ ≤ _ := Background.holder_nonnegative h22 a₁ a₂
    _ ≤ ENNReal.ofReal (P.W 0 k * M) * ENNReal.ofReal (P.W 1 l * M') := by
        rw [eLpNorm_enorm,eLpNorm_enorm]
        exact mul_le_mul' (h k) (h' l)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (P.W_nonneg 0 k) hM)]
        congr 1
        rw [ScalarPair.W,ScalarPair.W,GeometryPair.E]
        ring

end Caps

section Normal

variable {κ : NormalConstants} (P : NormalPair κ G) (m : Fin 2) (k : ℕ) {t : ℝ}

/-- The caps of `∇f` on every slice. -/
theorem slope_cap (ht : t ∈ Icc 0 S) :
    eLpNorm (P.A m P.frame 1 k (realArray P.frame (slopeTensor G P.symbol.f))) 2 (sliceFace G t) ≤
      ENNReal.ofReal (P.W m k * (2 * π * κ.Kb * √P.spectral.Λ)) := by
  refine tensor_cap P.toGeometryPair P.frame ht m k (slope_cylinder (symbol_cylinder _))
    (zero_le_one.trans κ.one_le_Kb) fun z θ hθ => ?_
  refine (congrArg (fun F : Space → ℝ => eLpNorm F 2 (G.area t z θ))
    (funext fun x => slope_length (q := (t,x)) ht P.symbol.f_joint θ)).trans_le ?_
  rw [mul_comm]
  exact (P.normal m).gradient_section t ht z θ hθ

/-- The caps of `f` on the slices at the two ends. -/
theorem value_cap (ht : t ∈ ({0,S} : Set ℝ)) :
    eLpNorm (P.A m P.frame 1 k fun q θ => single (P.symbol.f q θ)) 2 (sliceFace G t) ≤
      ENNReal.ofReal (P.W m k * κ.Kb) :=
  (single_cap P.toScalarPair m P.frame k P.symbol.f 2 _).trans_le
    (CompactNormal.end_slots P m k ht).1

theorem value_borel : JointBorel S fun q θ => single (P.symbol.f q θ) :=
  single_continuous.measurable.comp (TransportCap.joint_borel P.symbol.f_joint)

end Normal

end Curvature.Aggregation.CompactEndpoints
