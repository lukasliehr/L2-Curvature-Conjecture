import Curvature.Optical.MassiveShear.Differentiation.Arrays
import Curvature.Optical.MassiveShear.Differentiation.Fibre

/-!
# The physical first derivatives of the split fields and of the shear

For `st:a19-massive-shear:differentiation`. The projected derivatives in the direction `bN` and in
the angle of a smooth screen field with moderate arrays are given by moderate arrays. So
`D_{bN}U`, `D_ωU` and `D_ωχ̂` are square integrable on every cut together with their gradients and
belong to the domain of the block.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry (two one)
open Heat.Parameter (Time)
open Massive (W₂)
open PhaseSlab (chiHat tau)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

section Squares

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {P : Patch} {r : ℕ} {s : ℝ}
    {f : ℝ × Space × X → (ℝ × Space) [×r]→L[ℝ] ℝ} {t : Time S} (v : ℝ) {ϑ : X}

/-- A smooth screen tensor given by a square integrable array is square integrable on the cuts. -/
theorem Prepared.Tame.square (hf : D.Tame P f) (hk : ϑ ∈ interior P.K)
    {A : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} (hA : D.phase.ScreenTensor (P.ang ϑ) A)
    (he : ∀ y, A (t.val,y) = f (t.val,y,ϑ)) : (D.sheet v (P.ang ϑ) t).Square A where
  tensor := hA
  value := by
    have h₁ := hf.value (|v|+1) t v ϑ (lt_add_one _) hk
    have h₂ : (fun y => A ((D.sheet v (P.ang ϑ) t).Φ y)) =
        fun y => f (t.val,(D.face v (P.ang ϑ)).x (t.val,y),ϑ) := funext fun y => he _
    rw [h₂]
    exact h₁
  slope := ⟨fun y => D.dpA P f (t.val,(D.face v (P.ang ϑ)).x (t.val,y),ϑ),
    fun y w => D.toGeometry.DP_array P t.property hA he (hf.diff
      (t.val,(D.face v (P.ang ϑ)).x (t.val,y),ϑ) ⟨t.property,mem_univ _,hk⟩) w,
      hf.slope (|v|+1) t v ϑ (lt_add_one _) hk⟩

variable {F : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ} (hF : D.phase.ScreenField F)
    (he : ∀ y, ∀ ξ ∈ interior P.K, F (t.val,y) (P.ang ξ) = f (t.val,y,ξ))
include hF he

/-- The array of `D_{bN}F`. -/
theorem radialD_array (hd : ∀ z ∈ Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K),
      DifferentiableAt ℝ (fun q => f (z.1,q)) z.2) (hk : ϑ ∈ interior P.K) (x : Space) :
    radialD D.phase F (t.val,x) (P.ang ϑ) = D.drA P f (t.val,x,ϑ) := by
  have h₁ : radial D.phase (P.ang ϑ) (t.val,x) = (0,D.radialV P (t.val,x,ϑ)) :=
    Prod.ext (smul_zero _) rfl
  rw [radialD,h₁]
  exact D.toGeometry.DP_array P t.property (screen_tensor hF (mem_univ (P.ang ϑ)))
    (fun y => he y ϑ hk) (hd (t.val,x,ϑ) ⟨t.property,mem_univ _,hk⟩) (D.radialV P (t.val,x,ϑ))

/-- The array of `D_ωF`. -/
theorem dang_field_array (hd : ∀ z ∈ Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K),
      DifferentiableAt ℝ (fun q => f (z.1,q)) z.2) (hk : ϑ ∈ interior P.K) (x : Space)
    (ν : TangentSpace 𝓘(ℝ,X) (P.ang ϑ)) :
    D.phase.dang (t.val,x) (F (t.val,x)) (P.ang ϑ) ν =
      D.daA P ((mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) P.ψ (P.ang ϑ) : X →L[ℝ] X) ν) f (t.val,x,ϑ) :=
  D.toGeometry.dang_array P t.property (P.subset (interior_subset hk))
    (fun θ => hF.screen (t.val,x) t.property θ (mem_univ θ))
      (eventually_of_mem (isOpen_interior.mem_nhds hk) fun ξ hξ => he x ξ hξ)
        (hd (t.val,x,ϑ) ⟨t.property,mem_univ _,hk⟩) ν

/-- `D_{bN}F` is square integrable on the cuts together with its gradient. -/
theorem square_radial (hf : D.Tame P f) (hf' : D.Tame P (D.drA P f)) (hk : ϑ ∈ interior P.K) :
    (D.sheet v (P.ang ϑ) t).Square fun p => radialD D.phase F p (P.ang ϑ) :=
  hf'.square v hk (screen_tensor (radialD_screen hF) (mem_univ (P.ang ϑ)))
    fun y => radialD_array hF he hf.diff hk y

/-- `D_ωF` is square integrable on the cuts together with its gradient. -/
theorem square_angular (hf : D.Tame P f) (hf' : ∀ ζ, D.Tame P (D.daA P ζ f))
    (hk : ϑ ∈ interior P.K) (ν : TangentSpace 𝓘(ℝ,X) (P.ang ϑ)) :
    (D.sheet v (P.ang ϑ) t).Square fun p => D.phase.dang p (F p) (P.ang ϑ) ν :=
  (hf' _).square v hk (dang_tensor hF (mem_univ (P.ang ϑ)) ν)
    fun y => dang_field_array hF he hf.diff hk y ν

end Squares

section Fields

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The extension of the field `U` at the time `t` to a smooth screen field on the slab. -/
abbrev Prepared.at (D : Prepared K T prof S h η) {r : ℕ}
    (F : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ) (t : Time S) :
    ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ := D.phase.still fun x θ => F (t.val,x) θ

variable (H : D.Split U Z) (v : ℝ) (θ : Sphere) (t : Time S)
include H

theorem Prepared.Split.fields : D.phase.ScreenField (D.at U t) ∧ D.phase.ScreenField (D.at Z t) :=
  ⟨(H.sliceField t.property).1.field,(H.sliceField t.property).2.field⟩

/-- The extensions have the values of the fields at the time `t`. -/
theorem Prepared.Split.at_value (x : Space) (θ : Sphere) :
    D.at U t (t.val,x) θ = U (t.val,x) θ ∧ D.at Z t (t.val,x) θ = Z (t.val,x) θ :=
  ⟨(H.sliceField t.property).1.value x (mem_univ θ),
    (H.sliceField t.property).2.value x (mem_univ θ)⟩

/-- The fields and their derivatives `D_{bN}U`, `D_ωU` are square integrable on every cut together
with their gradients. -/
theorem Prepared.Split.squares :
    ((D.sheet v θ t).Square (fun p => D.at U t p θ) ∧
      (D.sheet v θ t).Square fun p => D.at Z t p θ) ∧
    ((D.sheet v θ t).Square (fun p => radialD D.phase (D.at U t) p θ) ∧
      (D.sheet v θ t).Square fun p => radialD D.phase (D.at Z t) p θ) ∧
    ∀ ν : TangentSpace 𝓘(ℝ,X) θ,
      (D.sheet v θ t).Square (fun p => D.phase.dang p (D.at U t p) θ ν) ∧
        (D.sheet v θ t).Square fun p => D.phase.dang p (D.at Z t p) θ ν := by
  obtain ⟨P,hθ,hK⟩ := Patch.exists θ
  have h₁ : P.ang (P.ψ θ) = θ := P.ψ.left_inv hθ
  have hk : P.ψ θ ∈ interior P.K := mem_interior_iff_mem_nhds.mpr hK
  have hu : D.Tame P (fieldA P U) := Moderate.tame (fun V => (H.moderate P V).1) (by norm_num)
  have hz : D.Tame P (fieldA P Z) := Moderate.tame (fun V => (H.moderate P V).2) (by norm_num)
  have hu' : D.Tame P (D.drA P (fieldA P U)) :=
    Moderate.tame (fun V => (H.moderate P V).1.drA) (by norm_num)
  have hz' : D.Tame P (D.drA P (fieldA P Z)) :=
    Moderate.tame (fun V => (H.moderate P V).2.drA) (by norm_num)
  have hu'' (ζ : X) : D.Tame P (D.daA P ζ (fieldA P U)) :=
    Moderate.tame (fun V => (H.moderate P V).1.daA ζ) (by norm_num)
  have hz'' (ζ : X) : D.Tame P (D.daA P ζ (fieldA P Z)) :=
    Moderate.tame (fun V => (H.moderate P V).2.daA ζ) (by norm_num)
  have eu (y : Space) (ξ : X) (_ : ξ ∈ interior P.K) :
      D.at U t (t.val,y) (P.ang ξ) = fieldA P U (t.val,y,ξ) := (H.at_value t y _).1
  have ez (y : Space) (ξ : X) (_ : ξ ∈ interior P.K) :
      D.at Z t (t.val,y) (P.ang ξ) = fieldA P Z (t.val,y,ξ) := (H.at_value t y _).2
  obtain ⟨fu,fz⟩ := H.fields t
  have h₂ := hu.square v hk (screen_tensor fu (mem_univ (P.ang (P.ψ θ)))) fun y => eu y _ hk
  have h₃ := hz.square v hk (screen_tensor fz (mem_univ (P.ang (P.ψ θ)))) fun y => ez y _ hk
  have h₄ := square_radial v fu eu hu hu' hk
  have h₅ := square_radial v fz ez hz hz' hk
  have h₆ := square_angular v fu eu hu hu'' hk
  have h₇ := square_angular v fz ez hz hz'' hk
  rw [h₁] at h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨⟨h₂,h₃⟩,⟨h₄,h₅⟩,fun ν => ⟨h₆ ν,h₇ ν⟩⟩

omit H in
/-- The angular derivative of the trace-free shear is square integrable on every cut together with
its gradient. -/
theorem Prepared.shear_square (ν : TangentSpace 𝓘(ℝ,X) θ) : (D.sheet v θ t).Square
    fun p => D.phase.dang p (fun θ => two (chiHat D.phase p θ)) θ ν := by
  obtain ⟨P,hθ,hK⟩ := Patch.exists θ
  have h₁ : P.ang (P.ψ θ) = θ := P.ψ.left_inv hθ
  have hk : P.ψ θ ∈ interior P.K := mem_interior_iff_mem_nhds.mpr hK
  have hs := Geometry.Exterior.shearA P D.exterior D.coordinates
  have h₂ := square_angular v (t := t) (F := fun p θ => two (chiHat D.phase p θ))
    (chiHat_screen D.phase)
    (fun y ξ _ => Geometry.shearA_eq P (z := (t.val,y,ξ)) t.property) (hs.tame le_rfl)
      (fun ζ => (hs.daA D.exterior D.coordinates ζ).tame le_rfl) hk
  rw [h₁] at h₂
  exact h₂ ν

end Fields

end Curvature.Optical.MassiveShear
