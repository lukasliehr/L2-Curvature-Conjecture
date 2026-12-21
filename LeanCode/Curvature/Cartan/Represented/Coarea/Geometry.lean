import Curvature.Cartan.Represented.Coarea.Slab

/-!
# The spatial gradient for the signed Cartan phase

Part (1) of st:cartan-wave:represented uses the opposite sign from
the positive optical convention. Only the regular-level hypothesis is
needed for the area and disintegration formulas.
-/

open Filter Module Set MeasureTheory IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

namespace PhaseFamily
open CutCoarea Coarea

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M] {ν : Measure Γ} {C₀ : ℝ}
    (P : PhaseFamily h C₀ ν) (γ : Γ) (w : Angular.Sphere)


theorem phase_deriv (p : P.region γ) :
    mvfderiv I (P.u γ w ∘ (Subtype.val : P.region γ → M)) p =
      mvfderiv I (P.u γ w) p.val :=
  deriv_restrict _ p (((P.smooth γ w).contMDiffAt ((P.region γ).isOpen.mem_nhds p.property)
    ).mdifferentiableAt (by simp))

theorem spatial_gradient (p : P.region γ) :
    sliceGradient I (metric (P.region γ) g) (t ∘ Subtype.val) (P.u γ w ∘ Subtype.val) p =
      (P.B γ w p.val)⁻¹ • (P.L γ w p.val - normal I g t p.val) := by
  have hp := p.property
  have hd : gradient I (metric (P.region γ) g) (P.u γ w ∘ Subtype.val) p =
      gradient I g (P.u γ w) p.val := by
    rw [gradient,P.phase_deriv]
    rfl
  have he : (P.B γ w p.val)⁻¹ • P.L γ w p.val = gradient I g (P.u γ w) p.val := by
    rw [(P.determined γ w p.val hp).2,inv_smul_smul₀ (P.positive γ w p.val hp).ne']
  have ht := (P.differential γ w p.val hp (normal I g t p.val)).trans
    (congrArg ((P.B γ w p.val)⁻¹ * ·) (P.normalized γ w p.val hp))
  rw [sliceGradient,hd,P.phase_deriv,P.normal_eq]
  change gradient I g (P.u γ w) p.val + mvfderiv I (P.u γ w) p.val (normal I g t p.val) •
    normal I g t p.val = _
  rw [ht,mul_neg_one,neg_smul,smul_sub,he,sub_eq_add_neg]

theorem spatial_square (p : P.region γ) :
    let G := metric (P.region γ) g
    let V := sliceGradient I G (t ∘ Subtype.val) (P.u γ w ∘ Subtype.val) p
    G p V V = ((P.B γ w p.val)⁻¹)^2 := by
  intro G V
  have hz : g p.val (P.L γ w p.val - normal I g t p.val)
      (P.L γ w p.val - normal I g t p.val) = 1 := by
    rw [map_sub (g p.val),sub_apply,map_sub,map_sub,P.null γ w p.val p.property,
      P.normalized γ w p.val p.property,C.metric.symm p.val (normal I g t p.val),
      P.normalized γ w p.val p.property,normal_unit (C.timelike p.val)]
    norm_num
  rw [show V = _ from P.spatial_gradient γ w p]
  change g p.val (_ • _) (_ • _) = _
  rw [map_smul (g p.val),smul_apply,map_smul,hz,smul_eq_mul,smul_eq_mul,mul_one,sq]

theorem faceSetting (hi : (interior (P.cut γ)).Nonempty) :
    NullSetting (V := X) I (metric (P.region γ) g) (P.timeDomain γ hi)
      (t ∘ Subtype.val) (fun r => Leaf J t (P.index γ hi r)) (P.leaf γ hi)
      (P.u γ w ∘ Subtype.val) := by
  refine ⟨P.open_slab γ hi, scalar_restrict _ (P.interior_region γ)
    (scalar_contMDiff C.clock).contMDiffOn,
    scalar_restrict _ (P.interior_region γ) (P.smooth γ w),?_⟩
  intro p hp
  have H := P.spatial_square γ w p
  dsimp only at H
  rw [hp,map_zero] at H
  exact (sq_pos_of_pos (inv_pos.mpr (P.positive γ w p.val p.property))).ne H

theorem face_b (hi : (interior (P.cut γ)).Nonempty) (p : P.region γ) :
    (P.faceSetting γ w hi).b p = P.B γ w p.val := by
  rw [NullSetting.b, P.spatial_square γ w p, Real.sqrt_sq (inv_pos.mpr
    (P.positive γ w p.val p.property)).le,inv_inv]

end PhaseFamily
end Curvature.Cartan
