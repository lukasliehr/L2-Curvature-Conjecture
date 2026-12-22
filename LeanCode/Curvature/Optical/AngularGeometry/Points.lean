import Curvature.Optical.AngularGeometry.Derived

/-!
# Evaluation of the slab fields in the preferred charts

At a point and an angle the preferred charts identify the tangent spaces with the model fibres.
Every field and every derivative of `st:fm114-1:geometry` then equals the corresponding field of
the chart calculus, so that the identities proved in charts hold on the slab.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A} {r : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

/-- The optical family in the preferred charts of a point and an angle. -/
def optical (p : ℝ × M) (θ : A) : LocalOptics (ℝ × E) G :=
  P.optics (preferred_atlas p) (chart_mem_maximalAtlas θ)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The coordinates of the point and the angle in their preferred charts. -/
def point (_ : PositivePhase D G O) (p : ℝ × M) (θ : A) : (ℝ × E) × G :=
  (coords (preferred p) p,chartAt G θ θ)

variable {P}

theorem mem_point (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) : P.point p θ ∈ (P.optical p θ).R :=
  P.mem_optics (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p)
    (preferred_angle hθ)

omit [FiniteDimensional ℝ E] in
theorem frame_id (p : ℝ × M) : frame (preferred p) p = .id ℝ (ℝ × E) :=
  ContinuousLinearMap.ext fun X => frame_preferred p X

omit [FiniteDimensional ℝ E] in
theorem pull_id (T : (ℝ × E) [×r]→L[ℝ] ℝ) : pull (.id ℝ (ℝ × E)) T = T := rfl

/-! ### Fields at a point -/

section Values

variable {f : ℝ × M → F} {f' : Components E M G F} {Y : ℝ × M → ℝ × E}
    {Y' : Components E M G (ℝ × E)} {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}
    {T' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)}
    {a : ℝ × M → (ℝ × E) →L[ℝ] ℝ} {a' : Components E M G ((ℝ × E) →L[ℝ] ℝ)}
    {S : ℝ × M → Form (ℝ × E)} {S' : Components E M G (Form (ℝ × E))}

theorem Scalar.at (h : P.Scalar (chart_mem_maximalAtlas θ) θ f f') (hp : p.1 ∈ J.carrier) :
    f p = f' (preferred_atlas p) (P.point p θ) :=
  h.value _ (preferred_atlas p) p hp (preferred_source p)

theorem Vector.at (h : P.Vector (chart_mem_maximalAtlas θ) θ Y Y') (hp : p.1 ∈ J.carrier) :
    Y p = Y' (preferred_atlas p) (P.point p θ) := by
  have := h.value _ (preferred_atlas p) p hp (preferred_source p)
  rwa [frame_preferred] at this

theorem Tensor.at (h : P.Tensor (chart_mem_maximalAtlas θ) θ T T') (hp : p.1 ∈ J.carrier) :
    T p = T' (preferred_atlas p) (P.point p θ) := by
  have := h.value _ (preferred_atlas p) p hp (preferred_source p)
  rwa [frame_id,pull_id] at this

theorem Scalar.diff_at (h : P.Scalar (chart_mem_maximalAtlas θ) θ f f') (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) (X : ℝ × E) :
    NormalSlab.diff J f p X = (P.optical p θ).D (f' (preferred_atlas p)) (P.point p θ) X := by
  have := h.diff_value (preferred_angle hθ) (preferred_atlas p) hp (preferred_source p) X
  rwa [frame_preferred] at this

theorem Vector.cov_at (h : P.Vector (chart_mem_maximalAtlas θ) θ Y Y') (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) (X : ℝ × E) :
    D.cov p Y X = (P.optical p θ).cov (Y' (preferred_atlas p)) (P.point p θ) X := by
  have := h.cov_value (preferred_angle hθ) (preferred_atlas p) hp (preferred_source p) X
  rwa [frame_preferred,frame_preferred] at this

theorem Tensor.covT_at (h : P.Tensor (chart_mem_maximalAtlas θ) θ T T') (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) (X : ℝ × E) :
    D.covT p T X = (P.optical p θ).covT (T' (preferred_atlas p)) (P.point p θ) X := by
  have := h.covT_value (preferred_angle hθ) (preferred_atlas p) hp (preferred_source p) X
  rwa [frame_id,pull_id] at this

theorem Tensor.DP_at (h : P.Tensor (chart_mem_maximalAtlas θ) θ T T') (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) (X : ℝ × E) :
    P.DP θ T p X = (P.optical p θ).DP (T' (preferred_atlas p)) (P.point p θ) X := by
  have := h.DP_value (preferred_angle hθ) (preferred_atlas p) hp (preferred_source p) X
  rwa [frame_id,pull_id] at this

theorem DP₁_at (h : P.Tensor (chart_mem_maximalAtlas θ) θ (fun p => one (a p))
    (fun _ hχ q => one (a' hχ q))) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (X : ℝ × E) :
    P.DP₁ θ a p X = (P.optical p θ).DP₁ (a' (preferred_atlas p)) (P.point p θ) X :=
  congrArg unone (h.DP_at hp hθ X)

theorem DP₂_at (h : P.Tensor (chart_mem_maximalAtlas θ) θ (fun p => two (S p))
    (fun _ hχ q => two (S' hχ q))) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (X : ℝ × E) :
    P.DP₂ θ S p X = (P.optical p θ).DP₂ (S' (preferred_atlas p)) (P.point p θ) X :=
  congrArg untwo (h.DP_at hp hθ X)

theorem jet_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.jet p θ = (P.optical p θ).jet (P.point p θ) := P.jet_preferred hp hθ

theorem metric_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    D.metric p = (P.optical p θ).g (P.point p θ).1 := congrArg Jet.g (jet_at (P := P) hp hθ)

theorem proj_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.proj p θ = (P.optical p θ).proj (P.point p θ) := congrArg Jet.proj (jet_at hp hθ)

theorem T_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    D.T p = (P.optical p θ).T (P.point p θ).1 := congrArg Jet.T (jet_at (P := P) hp hθ)

theorem N_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.N p θ = (P.optical p θ).N (P.point p θ) := congrArg Jet.N (jet_at hp hθ)

theorem L_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.L p θ = (P.optical p θ).L (P.point p θ) := (comp_L _ (preferred_angle hθ)).at hp

theorem B_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.B p θ = (P.optical p θ).B (P.point p θ) := (comp_B _ (preferred_angle hθ)).at hp

theorem b_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.b p θ = (P.optical p θ).b (P.point p θ) := (comp_b _ (preferred_angle hθ)).at hp

variable (ϑ : TangentSpace 𝓘(ℝ,G) θ)

theorem W_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.W p θ ϑ = (P.optical p θ).W ϑ (P.point p θ) := by
  have h := (comp_W (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ) ϑ).at hp
  rwa [turn_preferred] at h

theorem bdot_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.bdot p θ ϑ = (P.optical p θ).bdot ϑ (P.point p θ) := by
  have h := (comp_bdot (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ) ϑ).at hp
  rwa [turn_preferred] at h

theorem dchi_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.dchi p θ ϑ = (P.optical p θ).dchi ϑ (P.point p θ) := by
  have h := (comp_dchi (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ) ϑ).at hp
  rw [turn_preferred] at h
  have h' := congrArg untwo h
  rw [untwo_two,untwo_two] at h'
  exact h'

theorem dzeta_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.dzeta p θ ϑ = (P.optical p θ).dzeta ϑ (P.point p θ) := by
  have h := (comp_dzeta (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ) ϑ).at hp
  rw [turn_preferred] at h
  have h' := congrArg unone h
  rw [unone_one,unone_one] at h'
  exact h'

theorem act_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (T : (ℝ × E) [×r]→L[ℝ] ℝ) :
    P.act p θ ϑ T = (P.optical p θ).J ϑ (P.point p θ) T := by
  rw [act,W_at ϑ hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  rfl

theorem act₁_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (a : (ℝ × E) →L[ℝ] ℝ) :
    P.act₁ p θ ϑ a = (P.optical p θ).J₁ ϑ (P.point p θ) a := congrArg unone (act_at ϑ hp hθ _)

theorem act₂_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (S : Form (ℝ × E)) :
    P.act₂ p θ ϑ S = (P.optical p θ).J₂ ϑ (P.point p θ) S := congrArg untwo (act_at ϑ hp hθ _)

theorem sharp_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (a : (ℝ × E) →L[ℝ] ℝ) :
    D.sharp p a = (P.optical p θ).sharp (P.point p θ) a := by
  rw [NormalSlab.sharp,metric_at (P := P) hp hθ]
  rfl

theorem mul_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (S C : Form (ℝ × E)) :
    D.mul p S C = (P.optical p θ).mul (P.point p θ) S C := by
  rw [NormalSlab.mul,metric_at (P := P) hp hθ]
  rfl

theorem contract_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (i : Fin (r+2)) (j : Fin (r+1))
    (T : (ℝ × E) [×(r+2)]→L[ℝ] ℝ) :
    D.contract p i j T = contr ((P.optical p θ).g (P.point p θ).1) i j T := by
  rw [NormalSlab.contract,metric_at (P := P) hp hθ]

theorem mulV_at (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (S : Form (ℝ × E))
    (a : (ℝ × E) →L[ℝ] ℝ) : D.mulV p S a = (P.optical p θ).mulV (P.point p θ) S a := by
  rw [NormalSlab.mulV,sharp_at (P := P) hp hθ]
  rfl

end Values

/-! ### Angular derivatives at a point -/

section Fibre

/-- The function `f` of the angle is given near `θ` by the smooth function `f'` of the preferred
coordinates, at the fixed point `p`. -/
structure Fibre (P : PositivePhase D G O) (p : ℝ × M) (θ : A) (f : A → F)
    (f' : (ℝ × E) × G → F) : Prop where
  smooth : (P.optical p θ).Smooth f'
  value : ∀ θ' ∈ (chartAt G θ).source ∩ O, f θ' = f' (coords (preferred p) p,chartAt G θ θ')

variable (ϑ : TangentSpace 𝓘(ℝ,G) θ)

theorem Fibre.angular {f : A → F} {f' : (ℝ × E) × G → F} (h : P.Fibre p θ f f')
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) : angular G f θ ϑ = dot (Θ := G) ϑ f' (P.point p θ) := by
  have he := angular_chart (chart_mem_maximalAtlas θ) P.isOpen (preferred_angle hθ)
    (h.smooth.angle (mem_point hp hθ)).differentiableAt.hasFDerivAt h.value ϑ
  rwa [turn_preferred] at he

theorem Fibre.proj (hp : p.1 ∈ J.carrier) :
    P.Fibre p θ (P.proj p) (P.optical p θ).proj where
  smooth := LocalOptics.smooth_proj
  value θ' hθ' := by
    have h := P.jet_chart (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p) hθ'
    rw [frame_id] at h
    exact congrArg Jet.proj h.eq

theorem Fibre.dang {T : A → (ℝ × E) [×r]→L[ℝ] ℝ} {T' : (ℝ × E) × G → (ℝ × E) [×r]→L[ℝ] ℝ}
    (h : P.Fibre p θ T T') (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.dang p T θ ϑ = (P.optical p θ).dang ϑ T' (P.point p θ) := by
  have hb : P.Fibre p θ (fun θ' => pull (P.proj p θ') (T θ')) ((P.optical p θ).bar T') := by
    refine ⟨Patch.Smooth.pull LocalOptics.smooth_proj h.smooth,fun θ' hθ' => ?_⟩
    rw [(Fibre.proj hp).value θ' hθ',h.value θ' hθ']
    rfl
  rw [PositivePhase.dang,hb.angular ϑ hp hθ,proj_at hp hθ]
  rfl

theorem Fibre.dangV {Y : A → ℝ × E} {Y' : (ℝ × E) × G → ℝ × E} (h : P.Fibre p θ Y Y')
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.dangV p Y θ ϑ = (P.optical p θ).dangV ϑ Y' (P.point p θ) := by
  rw [PositivePhase.dangV,h.angular ϑ hp hθ,proj_at hp hθ]
  rfl

theorem Fibre.one {a : A → (ℝ × E) →L[ℝ] ℝ} {a' : (ℝ × E) × G → (ℝ × E) →L[ℝ] ℝ}
    (h : P.Fibre p θ a a') : P.Fibre p θ (fun θ => one (a θ)) (fun q => one (a' q)) :=
  ⟨h.smooth.clm _,fun θ' hθ' => congrArg _ (h.value θ' hθ')⟩

theorem Fibre.two {S : A → Form (ℝ × E)} {S' : (ℝ × E) × G → Form (ℝ × E)}
    (h : P.Fibre p θ S S') : P.Fibre p θ (fun θ => two (S θ)) (fun q => two (S' q)) :=
  ⟨h.smooth.clm _,fun θ' hθ' => congrArg _ (h.value θ' hθ')⟩

theorem Fibre.dang₁ {a : A → (ℝ × E) →L[ℝ] ℝ} {a' : (ℝ × E) × G → (ℝ × E) →L[ℝ] ℝ}
    (h : P.Fibre p θ a a') (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.dang₁ p a θ ϑ = (P.optical p θ).dang₁ ϑ a' (P.point p θ) :=
  congrArg unone (h.one.dang ϑ hp hθ)

theorem Fibre.dang₂ {S : A → Form (ℝ × E)} {S' : (ℝ × E) × G → Form (ℝ × E)}
    (h : P.Fibre p θ S S') (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.dang₂ p S θ ϑ = (P.optical p θ).dang₂ ϑ S' (P.point p θ) :=
  congrArg untwo (h.two.dang ϑ hp hθ)

/-- Quantities which are formed from the data at a point are given by the chart data. -/
theorem Fibre.of_jet {φ : Jet (ℝ × E) → F} (hp : p.1 ∈ J.carrier)
    (hs : (P.optical p θ).Smooth (fun q => φ ((P.optical p θ).jet q))) :
    P.Fibre p θ (fun θ => φ (P.jet p θ)) (fun q => φ ((P.optical p θ).jet q)) := by
  refine ⟨hs,fun θ' hθ' => ?_⟩
  have h := P.jet_chart (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p) hθ'
  rw [frame_id] at h
  exact congrArg φ h.eq

end Fibre

end Curvature.Optical.AngularGeometry.PositivePhase
