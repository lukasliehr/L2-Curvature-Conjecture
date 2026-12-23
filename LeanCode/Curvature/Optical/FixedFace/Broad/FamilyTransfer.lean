import Curvature.Optical.FixedFace.Broad.ShearTransfer

/-!
# The angular derivatives of χ and ζ on all faces

Step 1 of `st:first-angular:broad-transfer:main` for the family of all faces and directions with
the two cap bounds. The time suprema of C and Z and the bulk norms of `∇^P_LC` and `∇^P_LZ` are
dominated by η with constants depending on K and Λ alone.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace.TransferCase

open Cylinder (Base domain)
open PlaneEnergy (rayNorm)
open Sharp (X)
open Sharp.Frame (SlabField Smooth)

variable {K Λ : ℝ}

/-- The face of a case. -/
def face (c : TransferCase K Λ) : PlaneEnergy K c.s := c.I.leaf

/-- The size η in the extended numbers. -/
def size (c : TransferCase K Λ) : ℝ≥0∞ := ENNReal.ofReal c.η

theorem eta_mem (c : TransferCase K Λ) : c.η ∈ Icc (0:ℝ) 1 := c.I.slab.range

theorem size_one (c : TransferCase K Λ) : c.size ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal c.eta_mem.2

theorem dominated_real {f : TransferCase K Λ → ℝ≥0∞} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ c, f c ≤ ENNReal.ofReal (A*c.η)) : f ≲ size :=
  .of_real A fun c => (h c).trans_eq (ENNReal.ofReal_mul hA)

section Ordinary

variable (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)
include hK hΛ

theorem ordinary (j : Fin 7) :
    (fun c : TransferCase K Λ => c.face.E (c.I.first j)) ≲ size ∧
      (fun c : TransferCase K Λ => c.face.S (c.I.first j)) ≲ size ∧
        (fun c : TransferCase K Λ => c.face.bulk (c.I.first j) 4) ≲ size := by
  obtain ⟨A,hA,H⟩ := broad_ordinary K Λ hK hΛ
  have h (c : TransferCase K Λ) : c.face.E (c.I.first j) + c.face.essentialS (c.I.first j) +
      c.face.mixed (c.I.first j) 4 + c.face.bulk (c.I.first j) 4 ≤ ENNReal.ofReal (A*c.η) := by
    have h := (H c.I.toBroadInputs c.I.σ c.I.a c.I.level).2
    exact (Finset.single_le_sum (f := fun i => c.I.coords.firstNorms c.I.level (full c.I.slab)
      (c.I.coords.listField c.I.level i)) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        ((le_add_right le_rfl).trans h)
  refine ⟨dominated_real hA.le fun c => ?_,dominated_real hA.le fun c => ?_,
    dominated_real hA.le fun c => ?_⟩
  · exact (le_add_right (le_add_right (le_add_right le_rfl))).trans (h c)
  · rw [← c.face.essentialS_eq (c.I.first_smooth j)]
    exact (le_add_right (le_add_right (le_add_left le_rfl))).trans (h c)
  · exact (le_add_left le_rfl).trans (h c)

theorem incoming_S : (fun c : TransferCase K Λ => c.face.S c.I.incoming) ≲ size := by
  obtain ⟨A,hA,H⟩ := broad_ordinary K Λ hK hΛ
  refine dominated_real hA.le fun c => ?_
  have h := (H c.I.toBroadInputs c.I.σ c.I.a c.I.level).2
  rw [← c.face.essentialS_eq c.I.incoming_smooth]
  exact (le_add_left le_rfl).trans h

/-- The product of two ordinary fields. -/
theorem product (i j : Fin 7) : Controlled (fun c : TransferCase K Λ => c.face) size
    fun c y => c.face.length (c.I.first i) y*c.face.length (c.I.first j) y where
  continuous c := (c.face.length_continuous (c.I.first_smooth i)).mul
    (c.face.length_continuous (c.I.first_smooth j))
  bound := .trans (.of_le fun c => c.face.bulk_four (c.I.first_smooth i) (c.I.first_smooth j))
    (((ordinary hK hΛ i).2.2.mul (ordinary hK hΛ j).2.2).trans (.drop size_one))

theorem gradient (j : Fin 7) : Controlled (fun c : TransferCase K Λ => c.face) size
    fun c => c.face.length (c.face.gradient (c.I.first j)) :=
  .length (fun c => c.face.gradient_smooth (c.I.first_smooth j)) (.le_of (fun c => by
    rw [c.face.E_eq]
    exact le_add_right (le_add_right (le_add_right (le_add_left le_rfl))))
      (ordinary hK hΛ j).1)

omit hK hΛ in
theorem flux : Controlled (fun c : TransferCase K Λ => c.face) size fun c => c.I.curvature :=
  ⟨fun c => c.I.curvature_continuous,.of_le fun c => c.I.curvature_le⟩

theorem sourceC_controlled : Controlled (fun c : TransferCase K Λ => c.face) size
    fun c y => K*c.I.sourceC y :=
  ((((gradient hK hΛ 0).add (product hK hΛ 2 0)).add ((product hK hΛ 3 0).scale 5)).add
    (flux.scale 3)).scale K

theorem sourceZ_controlled : Controlled (fun c : TransferCase K Λ => c.face) size
    fun c y => K*c.I.sourceZ y :=
  (((((gradient hK hΛ 1).add ((product hK hΛ 3 1).scale 2)).add (product hK hΛ 0 6)).add
    (product hK hΛ 0 4)).add (flux.scale 3)).scale K

end Ordinary

/-! ### The transport estimates -/

theorem cap_C (c : TransferCase K Λ) : c.face.cap c.I.faceC 2 = c.I.capNorm 2 .C := by
  have h : (fun x : X => c.face.length c.I.faceC (0,x)) =
      fun x => c.I.length .C (c.I.point (0,x)) :=
    funext fun x => c.I.faceC_length ⟨left_mem_Icc.mpr c.face.time.1.le,mem_univ x⟩
  rw [PlaneEnergy.cap,h]
  rfl

theorem cap_Z (c : TransferCase K Λ) : c.face.cap c.I.faceZ 2 = c.I.capNorm 2 .Z := by
  have h : (fun x : X => c.face.length c.I.faceZ (0,x)) =
      fun x => c.I.length .Z (c.I.point (0,x)) :=
    funext fun x => c.I.faceZ_length ⟨left_mem_Icc.mpr c.face.time.1.le,mem_univ x⟩
  rw [PlaneEnergy.cap,h]
  rfl

theorem K_nonneg (c : TransferCase K Λ) : 0 ≤ K := zero_le_one.trans c.I.one_le

theorem sourceC_nonneg (c : TransferCase K Λ) (y : Base) : 0 ≤ K*c.I.sourceC y := by
  have n {r : ℕ} (F : SlabField 0 r) := c.I.leaf.length_nonneg F y
  have h₀ := c.I.curvature_nonneg y
  have h₁ := n (c.I.leaf.gradient (c.I.first 0))
  have h₂ := n (c.I.first 0)
  have h₃ := n (c.I.first 2)
  have h₄ := n (c.I.first 3)
  have hK := c.K_nonneg
  unfold FaceDirection.sourceC
  positivity

theorem sourceZ_nonneg (c : TransferCase K Λ) (y : Base) : 0 ≤ K*c.I.sourceZ y := by
  have n {r : ℕ} (F : SlabField 0 r) := c.I.leaf.length_nonneg F y
  have h₀ := c.I.curvature_nonneg y
  have h₁ := n (c.I.leaf.gradient (c.I.first 1))
  have h₂ := n (c.I.first 0)
  have h₃ := n (c.I.first 1)
  have h₄ := n (c.I.first 3)
  have h₅ := n (c.I.first 4)
  have h₆ := n (c.I.first 6)
  have hK := c.K_nonneg
  unfold FaceDirection.sourceZ
  positivity

section Transport

variable (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)
include hK hΛ

theorem S_C : (fun c : TransferCase K Λ => c.face.S c.I.faceC) ≲ size := by
  refine ray_transport (H := fun c : TransferCase K Λ => c.face) (fun c => c.I.faceC_smooth)
    (fun c => c.I.rays_continuous) (fun c => c.I.rays_nonneg) (fun c => c.I.rayNorm_one)
      zero_le_two (sourceC_controlled hK hΛ).continuous sourceC_nonneg
        (fun c y hy => c.I.transport_C hy) ?_ (sourceC_controlled hK hΛ).integrated
  refine dominated_real (zero_le_one.trans hK) fun c => ?_
  rw [c.cap_C]
  exact (le_add_right le_rfl).trans ((le_add_left le_rfl).trans c.angularCap)

theorem mixed_C : Controlled (fun c : TransferCase K Λ => c.face) size
    fun c y => c.I.rays y*c.face.length c.I.faceC y :=
  ray_controlled (H := fun c : TransferCase K Λ => c.face) (fun c => c.I.faceC_smooth)
    (fun c => c.I.rays_continuous) (fun c => c.I.rayNorm_one) (S_C hK hΛ)

theorem S_Z : (fun c : TransferCase K Λ => c.face.S c.I.faceZ) ≲ size := by
  have hf := (mixed_C hK hΛ).add (sourceZ_controlled hK hΛ)
  refine ray_transport (H := fun c : TransferCase K Λ => c.face) (fun c => c.I.faceZ_smooth)
    (fun c => c.I.rays_continuous) (fun c => c.I.rays_nonneg) (fun c => c.I.rayNorm_one)
      zero_le_two hf.continuous (fun c y => add_nonneg (mul_nonneg (c.I.rays_nonneg y)
        (c.I.leaf.length_nonneg _ y)) (c.sourceZ_nonneg y))
          (fun c y hy => c.I.transport_Z hy) ?_ hf.integrated
  refine dominated_real (zero_le_one.trans hK) fun c => ?_
  rw [c.cap_Z]
  exact (le_add_left le_rfl).trans ((le_add_left le_rfl).trans c.angularCap)

theorem bulk_LC : (fun c : TransferCase K Λ => c.face.bulk (c.face.DL c.I.faceC) 2) ≲ size :=
  (((mixed_C hK hΛ).scale 2).add (sourceC_controlled hK hΛ)).bulk
    fun c _ hy => c.I.transport_C hy

theorem bulk_LZ : (fun c : TransferCase K Λ => c.face.bulk (c.face.DL c.I.faceZ) 2) ≲ size :=
  (((ray_controlled (H := fun c : TransferCase K Λ => c.face) (fun c => c.I.faceZ_smooth)
    (fun c => c.I.rays_continuous) (fun c => c.I.rayNorm_one) (S_Z hK hΛ)).scale 2).add
      ((mixed_C hK hΛ).add (sourceZ_controlled hK hΛ))).bulk fun c _ hy => c.I.transport_Z hy

end Transport

end Curvature.Optical.FixedFace.TransferCase
