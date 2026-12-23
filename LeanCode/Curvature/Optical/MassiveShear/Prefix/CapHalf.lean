import Curvature.Optical.Hodge.Analysis.Energy
import Curvature.Optical.Massive.Commutator.Parallel
import Curvature.Optical.MassiveShear.Prefix.Curvature

/-!
# The cap norm of the torsion

For Theorem `st:fd115-2:massive`, item 2 of `st:a19-massive-shear:setting`. The norm of `H^{1/2}` in
the area pairing depends only on the metric of the cap and on the frame, since the graph is the
closure of the smooth compactly supported sections. So the term of the first-order energy of the
sharp prefix bounds the cap norm of ζ on the face.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Sharp (X)

set_option backward.isDefEq.respectTransparency false

section General

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

local notation "V" => Hodge.Components 𝕜 r
local notation "W" => Hodge.Gradient 𝕜 r

private def coreOf (μ : Measure X) (D : (X → V) → X → W) :
    Set (WithLp 2 (Lp V 2 μ × Lp W 2 μ)) :=
  {z | ∃ u : X → V, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ⇑z.ofLp.1 =ᵐ[μ] u ∧ ⇑z.ofLp.2 =ᵐ[μ] D u}

private theorem size_congr {μ ν : Measure X} (hμ : μ = ν) {D D' : (X → V) → X → W} (hD : D = D')
    (Γ : Submodule 𝕜 (WithLp 2 (Lp V 2 μ × Lp W 2 μ)))
    (Γ' : Submodule 𝕜 (WithLp 2 (Lp V 2 ν × Lp W 2 ν)))
    (h : (Γ : Set (WithLp 2 (Lp V 2 μ × Lp W 2 μ))) = coreOf μ D)
    (h' : (Γ' : Set (WithLp 2 (Lp V 2 ν × Lp W 2 ν))) = coreOf ν D')
    (hi : Function.Injective
      ((WithLp.fstL 2 𝕜 (Lp V 2 μ) (Lp W 2 μ)).comp Γ.topologicalClosure.subtypeL))
    (hi' : Function.Injective
      ((WithLp.fstL 2 𝕜 (Lp V 2 ν) (Lp W 2 ν)).comp Γ'.topologicalClosure.subtypeL))
    {f : X → V} (hf : MemLp f 2 μ) (hf' : MemLp f 2 ν) (a : ℝ) :
    (Interpolation.inclusion ((WithLp.fstL 2 𝕜 (Lp V 2 μ) (Lp W 2 μ)).comp
      Γ.topologicalClosure.subtypeL).toLinearMap hi).size a (hf.toLp f) =
    (Interpolation.inclusion ((WithLp.fstL 2 𝕜 (Lp V 2 ν) (Lp W 2 ν)).comp
      Γ'.topologicalClosure.subtypeL).toLinearMap hi').size a (hf'.toLp f) := by
  subst hμ hD
  obtain rfl : Γ = Γ' := SetLike.coe_injective (h.trans h'.symm)
  rfl

private theorem cov_congr {g g' : BilinearField 𝓘(ℝ,X) X} (h : g = g')
    (hg : IsRiemannian 𝓘(ℝ,X) g) (hg' : IsRiemannian 𝓘(ℝ,X) g') (U U' : TangentField X X)
    (x w : X) :
    g x (hg.cov U U' x) w = g' x (hg'.cov U U' x) w := by
  subst h
  rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {s t : ℝ}
    {H H' : Hodge.Setting s E M}

/-- The gradient of sections depends only on the metric of the leaf and on the frame. -/
theorem grad_congr (ht : t ∈ Icc 0 s) (hγ : ∀ y, H.γ (t,y) = H'.γ (t,y)) (he : H.e = H'.e)
    (u : X → V) : H.grad ht u = H'.grad ht u := by
  have hω (i j k : Fin 2) (x : X) : H.omega ht i j k x = H'.omega ht i j k x := by
    have ha (i : Fin 2) : H.axis t i = H'.axis t i := by
      unfold Hodge.Setting.axis
      rw [he]
    rw [Hodge.Setting.omega,Hodge.Setting.omega,← ha,← ha,← he]
    exact cov_congr (funext hγ) (H.γ_metric ht) (H'.γ_metric ht) _ _ x _
  funext x
  refine PiLp.ext fun i => ?_
  change fderiv ℝ u x (H.e t x i) - Hodge.Components.action (fun j k => H.omega ht i j k x) (u x) =
    fderiv ℝ u x (H'.e t x i) - Hodge.Components.action (fun j k => H'.omega ht i j k x) (u x)
  rw [he]
  simp only [hω]

/-- The interpolation norms of a leaf depend only on its metric and on the frame. -/
theorem HsSize_congr (ht : t ∈ Icc 0 s) (hμ : H.area t = H'.area t)
    (hγ : ∀ y, H.γ (t,y) = H'.γ (t,y)) (he : H.e = H'.e) {f : X → V}
    (hf : MemLp f 2 (H.area t)) (hf' : MemLp f 2 (H'.area t)) (a : ℝ) :
    H.HsSize ht a (hf.toLp f) = H'.HsSize ht a (hf'.toLp f) :=
  size_congr hμ (funext fun u => grad_congr ht hγ he u) (H.core ht 𝕜 r) (H'.core ht 𝕜 r) rfl rfl
    (H.include₁_injective ht 𝕜 r) (H'.include₁_injective ht 𝕜 r) hf hf' a

/-- The energy of a continuous list bounds the cap norm of its values at time zero. -/
theorem cap_of_energy {u : ℝ × X → V} (hu : ContinuousOn u (Icc 0 s ×ˢ univ)) {c : ℝ≥0∞}
    (hc : c < ⊤) (h : H.energy u ≤ c) :
    ∃ hm : MemLp (fun y => u (0,y)) 2 (H.area 0), H.HsSize H.initial (1/2) (hm.toLp _) ≤ c := by
  obtain ⟨F,-⟩ := H.energy_finite.mp (h.trans_lt hc)
  rw [(H.sizes F).2] at h
  have h₁ : H.capSize (F.value 0) ≤ c := le_add_self.trans h
  have he := F.cap_classical hu
  unfold Hodge.Setting.capSize at h₁
  split at h₁
  · rename_i hm
    have hm' : MemLp (fun y => u (0,y)) 2 (H.area 0) := hm.ae_eq he
    have h₂ : hm'.toLp _ = hm.toLp _ := (MemLp.toLp_eq_toLp_iff hm' hm).mpr he.symm
    exact ⟨hm',by rwa [h₂]⟩
  · exact absurd h₁ (not_le.mpr hc)

end General

variable {C : Sharp.Cutoff} {p : Heat.Profiles} {K₀ h η S : ℝ}
    (A : Bootstrap.Selection C p K₀ h η S) {G : Geometry S} {v : ℝ} {θ : Sphere}
    (H : Carries A.setting G v θ)

/-- The cap term of item 2. -/
theorem capHalf_le : H.face.capHalf (fun q => one (G.phase.jet q θ).zeta) ≤
    ENNReal.ofReal (Bootstrap.faceCost K₀ * η) := by
  have hz (y : X) : ((0:ℝ),y) ∈ ClosedData.cylinder 0 S X := ⟨A.setting.initial,mem_univ _⟩
  have hl : (fun y => H.face.comp (fun q => one (G.phase.jet q θ).zeta) (0,y)) =
      fun y => A.setting.list A.setting.zeta (0,y) :=
    funext fun y => (H.one_list (H.zeta_value (hz y))).symm
  have hs := (Massive.Commutator.list_smooth A.setting A.setting.zeta_smooth).continuousOn
  obtain ⟨hm,h⟩ := cap_of_energy (H := A.setting) (𝕜 := ℝ) (r := 1) hs ENNReal.ofReal_lt_top
    ((le_self_add.trans le_self_add).trans A.zeta)
  have hm' : MemLp (fun y => H.face.comp (fun q => one (G.phase.jet q θ).zeta) (0,y)) 2
      (H.face.setting.area 0) := by
    rw [hl,H.face_area A.setting.initial]
    exact hm
  rw [Face.capHalf,dif_pos hm']
  have hm₂ : MemLp (fun y => A.setting.list A.setting.zeta (0,y)) 2 (H.face.setting.area 0) :=
    hl ▸ hm'
  have h₁ : hm'.toLp _ = hm₂.toLp _ :=
    (MemLp.toLp_eq_toLp_iff hm' hm₂).mpr (EventuallyEq.of_eq hl)
  rw [h₁]
  exact (HsSize_congr (H := H.face.setting) (H' := A.setting) (𝕜 := ℝ) (r := 1) A.setting.initial
    (H.face_area A.setting.initial) (fun y => H.chart_gamma (hz y)) rfl hm₂ hm (1/2)).trans_le h

end Curvature.Optical.MassiveShear.Prefix
