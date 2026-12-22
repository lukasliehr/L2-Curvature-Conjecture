import Curvature.Optical.Bootstrap.Prefix.Branch

/-!
# Restriction of the straightening to each face

The two free label directions are inserted into the full spatial
differential. The prescribed velocity in the normal coordinates then
gives the transported-connection velocity in every spatial chart.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap.Branch

open Sharp (X)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open ClosedData (cylinder mem)
open NormalFoliation (spaceL)

variable {K₀ s t : ℝ} {σ : Sign} {w₀ : Sphere} (B : Branch K₀ s σ w₀) (z : ℝ)

local notation "S" => 𝓘(ℝ,Space)
local notation "W" => ClosedData.cylinder 0 s X

theorem face_germ {q : PlaneEvent} (hq : q ∈ W) :
    Slab.Germ (Icc 0 s) (B.face z) q := by
  let j (p : PlaneEvent) : ℝ × Labels := (p.1,z,p.2)
  have hj : ContDiff ℝ ∞ j := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  exact (B.smooth (j q) (mem hq.1)).precomp isOpen_univ (mem_univ _) hj.contDiffOn
    (fun _ h => mem h.1)

theorem face_chart {ρ : OpenPartialHomeomorph Space Space}
    (hρ : ρ ∈ maximalAtlas S ∞ Space) {q : PlaneEvent} (hq : q ∈ W)
    (hx : B.face z q ∈ ρ.source) :
    Slab.Germ (Icc 0 s) (ρ ∘ B.face z) q :=
  (B.face_germ z hq).postcomp hq ρ.open_source hx
    (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas hρ))

theorem face_deriv (ht : t ∈ Icc 0 s) (y : X) (v : X) :
    mfderiv 𝓘(ℝ,X) S (fun u => B.face z (t,u)) y v =
      fderiv ℝ (fun w => B.x (t,w)) (z,y) (0,v) := by
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun ((((B.slice_smooth ht).differentiable (by simp) (z,y)).hasFDerivAt.comp
    y (hasFDerivAt_prodMk_right z y)).fderiv) v

theorem face_velocity {ρ : OpenPartialHomeomorph Space Space}
    (hρ : ρ ∈ maximalAtlas S ∞ Space) {q : PlaneEvent} (hq : q ∈ W)
    (hx : B.face z q ∈ ρ.source) :
    fderivWithin ℝ (ρ ∘ B.face z) W q (1,0) =
      B.d.ambient.n (q.1,B.face z q) • mfderiv S S ρ (B.face z q) (B.d.V (q.1,B.face z q)).2 := by
  have hd := ((B.face_chart z hρ hq hx).regular hq).differentiableWithinAt (by simp)
  have h₀ := ClosedData.time_derivative hd
  have h₁ : DifferentiableAt ℝ ρ (B.face z q) :=
    (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_of_mem_maximalAtlas hρ hx)).differentiableAt (by simp)
  have h₂ := h₁.hasFDerivAt.comp_hasDerivWithinAt q.1
    (B.velocity q.1 hq.1 (z,q.2))
  rw [mfderiv_eq_fderiv]
  have hu := uniqueDiffOn_Icc B.d.lt _ hq.1
  refine (h₀.derivWithin hu).symm.trans ((h₂.derivWithin hu).trans ?_)
  exact map_smul _ _ _

theorem transport : Transported B.d univ (B.face z) z where
  isOpen := isOpen_univ
  continuous q h := ((B.face_germ z h.1).regular h.1).continuousWithinAt.mono inter_subset_left
  image _ h := B.full (mem h.1.1)
  level q h := B.phase q.1 h.1.1 (z,q.2)
  smooth _ hρ _ h hx := Coarea.ExtendsAt.germ_iff.mpr (B.face_chart z hρ h.1 hx)
  immersion q h := by
    intro u v huv
    rw [B.face_deriv z h.1.1,B.face_deriv z h.1.1] at huv
    exact congrArg Prod.snd (B.slice_injective h.1.1 _ huv)
  velocity _ hρ _ h hx := B.face_velocity z hρ h.1 hx

theorem comparison (q : PlaneEvent) (hq : q ∈ W) (v : X) :
    K₀⁻¹ * ‖v‖^2 ≤ (B.transport z).γ q v v ∧ (B.transport z).γ q v v ≤ K₀ * ‖v‖^2 := by
  have h := B.straight q.1 hq.1 (z,q.2) (0,v)
  simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at h
  rw [Transported.γ_apply,Transported.Z]
  erw [B.face_deriv z hq.1 q.2 v]
  exact h

theorem whole :
    BijOn (B.transport z).Φ W {p ∈ ClosedData.cylinder 0 s Space | B.d.U p = z} := by
  refine ⟨fun q hq => ⟨mem hq.1,B.phase q.1 hq.1 (z,q.2)⟩,?_,?_⟩
  · rintro ⟨t,x⟩ hx ⟨r,y⟩ hy he
    have ht : t = r := congrArg Prod.fst he
    subst r
    have hxy : B.x (t,z,x) = B.x (t,z,y) := congrArg Prod.snd he
    have hw : (z,x) = (z,y) := (B.slice_bijective hx.1).1 hxy
    have hw' : x = y := congrArg Prod.snd hw
    exact Prod.ext rfl hw'
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain ⟨⟨a,y⟩,he⟩ := (B.slice_bijective ht.1).2 x
    have hz : a = z := (B.phase t ht.1 (a,y)).symm.trans
      ((congrArg (fun u => B.d.U (t,u)) he).trans hx)
    subst a
    exact ⟨(t,y),mem ht.1,Prod.ext rfl he⟩

end Curvature.Optical.Bootstrap.Branch
