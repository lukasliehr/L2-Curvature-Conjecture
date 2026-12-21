import Curvature.Registration.ReferenceSlab.Smooth
import Curvature.Registration.ReferenceSlab
import Curvature.Registration.SignedReference

/-!
# Measurable retained branches

Every source restricts one of the original full phases. Joint
smoothness and the measurable finite-valued branch choice give
measurability before application of the time masks.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.UnitSources

open Angular (Sphere)
local notation "A" => 𝓡∂ 4
variable {terminal : Bool} {R : UnitSlab terminal}
    {n : ℕ} {ph : Fin n → UnitPhase R} (G : UnitSources ph)

theorem choose_measurable (F : Fin n → Sphere × R.M → ℝ) (hf : ∀ i, Measurable (F i)) :
    Measurable (fun z : (G.Γ × Sphere) × R.M => F (G.branch z.1.1) (z.1.2,z.2)) := by
  have hm : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hf
  exact hm.comp ((G.branch_measurable.comp measurable_fst.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd))

theorem masks :
    MeasurableSet {z : (G.Γ × Sphere) × R.M | R.τ z.2 ∈ G.cut z.1.1} ∧
    MeasurableSet {z : (G.Γ × Sphere) × R.M | R.τ z.2 ∈ interior (G.cut z.1.1)} := by
  have ht : Measurable (fun z : (G.Γ × Sphere) × R.M => R.τ z.2) :=
    R.slab.clock_smooth.continuous.measurable.comp measurable_snd
  have hb : Measurable (fun z : (G.Γ × Sphere) × R.M => (G.birth z.1.1).val) :=
    measurable_subtype_coe.comp (G.birth_measurable.comp measurable_fst.fst)
  have he := (measurable_const (a := UnitTime.sign terminal)).mul (ht.sub hb)
  refine ⟨(R.J.connected.measurableSet.preimage ht).inter
    (measurableSet_le measurable_const he),?_⟩
  have hc (γ : G.Γ) : interior (G.cut γ) =
      interior R.J.carrier ∩ {s | 0 < UnitTime.sign terminal * (s - (G.birth γ).val)} := by
    have h : G.cut γ = R.J.carrier ∩ if terminal then Iic (G.birth γ).val
        else Ici (G.birth γ).val := by
      cases terminal <;> ext x <;> simp [cut,UnitTime.cut,UnitTime.sign,sub_nonneg]
    rw [h,interior_inter]
    cases terminal <;> ext x <;> simp [UnitTime.sign,sub_pos]
  simp_rw [hc]
  exact (isOpen_interior.measurableSet.preimage ht).inter (measurableSet_lt measurable_const he)

variable {C₀ : ℝ} (hc : 1 ≤ C₀)
    (hb : ∀ i θ p, (ph i).b θ p ∈ Icc C₀⁻¹ C₀)

def family : Cartan.PhaseFamily R.cartan C₀ G.ν where
  sigma := G.sigma
  one_le := hc
  interval := R.J.carrier
  ord := R.J.connected
  subset := Subset.rfl
  birth := G.birth
  sign := fun _ => UnitTime.sign terminal
  signed _ := by cases terminal <;> simp [UnitTime.sign]
  measurable_birth := G.birth_measurable
  measurable_sign := measurable_const
  u γ := (G.phase γ).u
  B γ := (G.phase γ).b
  L γ := (G.phase γ).L
  measurable_u := (G.choose_measurable (fun i => Function.uncurry (ph i).u)
    (fun i => (ph i).smooth.continuous.measurable)).indicator G.masks.1
  smooth γ θ := (Coarea.scalar_contMDiff ((G.phase γ).setting θ).smooth_u).contMDiffOn
  measurable_deriv i := (G.choose_measurable (fun j z =>
    Connection.D A (R.C.e i) ((ph j).u z.1) z.2) (fun j =>
      (Coarea.scalar_contMDiff ((ph j).frame_derivative i)).continuous.measurable)).indicator G.masks.2
  bounds γ θ p _ := hb (G.branch γ) θ p
  differential γ θ p _ := (G.phase γ).differential θ p
  null γ θ p _ := (G.phase γ).null θ p
  normalized γ θ p _ := (G.phase γ).normalized θ p

theorem retains : G.Retains (G.family hc hb) :=
  ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

end Curvature.Registration.UnitSources
