import Curvature.Optical.Alignment.Shear.Entries
import Curvature.Optical.Alignment.Shear.Frame
import Curvature.Optical.Alignment.Shear.Lists
import Curvature.Optical.Planar.Weak.Moving

/-!
# The equation of the differentiated shear

Lemma `st:fd115-3:shear-equation`. For a splitting `∇̸(nχ) = D_tP_χ + G_χ` on a face the parallel
components of `C_v` satisfy
`D_tC_v = -W⌟D_tP_χ + 𝒯(W,D_tζ) - W⌟G_χ + 𝒯(nW,χ·(ζ+κ̄)) - 2κ̄(nW)χ - 𝒥_{nW,κ̄}χ
- n(C_vχ + χC_v + dC_v)` in distributions on the open face. The transport equation of `C_v` and the
torsion equation give the classical identity with `∇̸(nχ)` in place of the splitting.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open Dispersive.Rays (TransportedDatum)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open ScreenLists
open Sharp (openSlab slab)
open Sharp.Frame (ListSpace SlabField Word spatialGradient)
open Sobolev (HasWeakDeriv)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {Λ S K c : ℝ} {σ : Sign} {θ : Sphere}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

namespace FaceSetting

section Classical
variable {T : TransportedDatum S} {C : FaceChart T σ θ} (Q : FaceSetting C c K)
  (ϑ : TangentSpace (𝓡 2) θ) {z : ℝ × R₂}

/-- The right side of the equation of `C_v` with given lists `P'` of `D_tP_χ` and `G` of `G_χ`. -/
def shearSource (P' G : ℝ × R₂ → ListSpace (0+3)) (z : ℝ × R₂) : ListSpace (0+2) :=
  shearRate (T.slab.n (C.face c z)) ((T.phase σ).jet (C.face c z) θ).d
    (Q.list (flatSlot T σ θ ϑ) z) (Q.list (zetaField T σ θ) z) (Q.list (kappaBarField T σ θ) z)
    (Q.A.entries (Q.A.Dt (C.planeField c (zetaField T σ θ))) z)
    (Q.list (chiField T σ θ) z) (Q.list (shearSlot T σ θ ϑ) z) (P' z) (G z)

/-- The classical equation: the time derivative of `C_v` for the full gradient `∇̸(nχ)`. -/
theorem shear_classical (hz : z ∈ 𝓧) :
    Q.A.entries (Q.A.Dt (C.planeField c (shearSlot T σ θ ϑ))) z = Q.shearSource ϑ
      (Q.list ((T.phase σ).nabla θ fun q => T.slab.n q • chiField T σ θ q)) 0 z := by
  have hp : (C.face c z).1 ∈ Icc 0 S := hz.1
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h := Q.screenPair hz
  have hE (i j : Fin 2) : (T.phase σ).DP θ (shearSlot T σ θ ϑ) (C.face c z)
      ((T.phase σ).L (C.face c z) θ) ![Q.screen z i,Q.screen z j] = _ :=
    h.dchi_equation hp hθ ϑ T.vacuum i j
  have hβ (j : Fin 2) : (T.phase σ).beta (C.face c z) θ (Q.screen z j) =
      -(T.phase σ).DP θ (zetaField T σ θ) (C.face c z) ((T.phase σ).L (C.face c z) θ)
        ![Q.screen z j] - _ := h.beta_frame hp hθ j
  have hc : (fun p => two ((T.phase σ).jet p θ).chi) = chiField T σ θ := rfl
  rw [hc] at hE
  ext J
  rw [Q.list_time_two (shear_tensor T σ θ ϑ) hz,hE]
  change _ = shearRate _ _ _ _ _ _ _ _ _ _ J
  simp only [shearRate,PiLp.add_apply,PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul,
    hook_apply,twist_apply,slot_apply,compose_apply,turn_apply,ScreenLists.value,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Q.list_time_one (zeta_tensor T σ θ) hz,Q.list_one,Q.list_two,Q.lapse_chi hz,hβ,
    kappaBar_value,zeta_value,chi_value,shear_value,flat_value,Pi.zero_apply,PiLp.zero_apply]
  generalize T.slab.n (C.face c z) = n
  simp only [Fin.sum_univ_two]
  split_ifs <;> ring

/-- The equation of the differentiated shear for a transported datum: every weak time derivative
`P'` of the list of `P_χ` gives the weak time derivative of the list of `C_v`. -/
theorem shear_weak {p : Heat.Profiles} {M : ℝ} {P G : SlabField 0 3}
    (H : Q.Splitting p (chiField T σ θ) M P G) {P' : ℝ × R₂ → ListSpace (0+3)}
    (hP : HasWeakDeriv volume (openSlab S) [(1,0)] (Q.A.entries P) P') :
    HasWeakDeriv volume (openSlab S) [(1,0)] (Q.list (shearSlot T σ θ ϑ))
      (Q.shearSource ϑ P' (Q.A.entries G)) := by
  have hs := planeField_smooth C c (tensor_smooth (shear_tensor T σ θ ϑ))
  have hC := Q.A.weak_time_entries (Q.A.weakTime_classical hs)
  refine hC.congr EventuallyEq.rfl ?_
  filter_upwards [hP.unique H.equation,
    ae_restrict_mem (openSlab S).isOpen.measurableSet] with z hz hm
  have ht : z.1 ∈ Icc 0 S := Ioo_subset_Icc_self hm.1
  have hN : P' z = Q.list ((T.phase σ).nabla θ fun q => T.slab.n q • chiField T σ θ q) z -
      Q.A.entries G z := by
    rw [hz]
    refine (map_sub (Sharp.Frame.components (Q.A.e z.1 z.2) 0 3) _ _).trans ?_
    refine congrArg (fun F => Sharp.Frame.components (Q.A.e z.1 z.2) 0 3 F - _) ?_
    exact Q.gradient_planeField (lapse_tensor (chi_tensor T σ θ)) ht z.2
  refine (Q.shear_classical ϑ ⟨ht,mem_univ _⟩).trans ?_
  rw [shearSource,shearSource,shearRate,shearRate,hN,map_sub]
  simp only [Pi.zero_apply,map_zero]
  abel

/-- The list of `P_χ` has a square integrable weak time derivative. -/
theorem Splitting.rate {Q : FaceSetting C c K} {p : Heat.Profiles} {k : ℕ} {F : SlotField k}
    {M : ℝ} {P G : SlabField 0 (k+1)} (H : Q.Splitting p F M P G) :
    ∃ P' : ℝ × R₂ → ListSpace (0+(k+1)), MemLp P' 2 (slab S) ∧
      HasWeakDeriv volume (openSlab S) [(1,0)] (Q.A.entries P) P' := by
  have hE : Q.A.energy P < ⊤ := (le_self_add.trans H.bound).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨u⟩ : Nonempty (Q.A.Bulk P) := by
    by_contra h
    rw [Q.A.energy_outside h] at hE
    exact lt_irrefl _ hE
  exact ⟨_,u.time_mem,u.weak_entries⟩

end Classical

end FaceSetting

/-- Lemma `st:fd115-3:shear-equation`. The lists are the parallel components on the open face. The
list of `P_χ` has a square integrable weak time derivative `P'`, and the list of `C_v` has the
weak time derivative
`-W⌟P' + 𝒯(W,D_tζ) - W⌟G_χ + 𝒯(nW,χ·(ζ+κ̄)) - 2κ̄(nW)χ - 𝒥_{nW,κ̄}χ - n(C_vχ + χC_v + dC_v)`. -/
theorem shear_equation {p : Heat.Profiles} {η : ℝ} (D : SlabData p K Λ S η) (σ : Sign)
    (θ : Sphere) (c : ℝ) {M : ℝ} {P G : SlabField 0 3}
    (H : (D.planar σ θ c).Splitting p (chiField D.T σ θ) M P G) :
    (∃ P' : ℝ × R₂ → ListSpace (0+3), MemLp P' 2 (slab S) ∧
      HasWeakDeriv volume (openSlab S) [(1,0)] ((D.planar σ θ c).A.entries P) P') ∧
    ∀ (v : planeAt θ) (P' : ℝ × R₂ → ListSpace (0+3)),
      HasWeakDeriv volume (openSlab S) [(1,0)] ((D.planar σ θ c).A.entries P) P' →
      HasWeakDeriv volume (openSlab S) [(1,0)] ((D.planar σ θ c).list (D.shear σ θ v)) fun z =>
        shearRate (D.T.slab.n ((D.chart σ θ).face c z))
          ((D.T.phase σ).jet ((D.chart σ θ).face c z) θ).d
          ((D.planar σ θ c).list (D.flatW σ θ v) z) ((D.planar σ θ c).list (zetaField D.T σ θ) z)
          ((D.planar σ θ c).list (kappaBarField D.T σ θ) z)
          ((D.planar σ θ c).A.entries ((D.planar σ θ c).A.Dt
            ((D.chart σ θ).planeField c (zetaField D.T σ θ))) z)
          ((D.planar σ θ c).list (chiField D.T σ θ) z)
          ((D.planar σ θ c).list (D.shear σ θ v) z) (P' z) ((D.planar σ θ c).A.entries G z) :=
  ⟨H.rate,fun v _ hP => (D.planar σ θ c).shear_weak ((identifyPlane θ).symm v) H hP⟩

end Curvature.Optical.Alignment
