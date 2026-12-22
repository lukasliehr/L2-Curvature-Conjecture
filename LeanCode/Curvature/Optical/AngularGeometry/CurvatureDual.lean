import Curvature.Optical.AngularGeometry.CurvatureSmooth

/-!
# The dual component is smooth up to the endpoints

For `st:fm114-1:geometry`. Two projected vectors near a point have nonzero volume with `T` and `N`.
The quotient of the curvature by this volume is `2σ`, and both factors are smooth in every product
chart up to the included endpoints.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open ClosedData (coords)
open NormalFoliation.OrientedVolume (timeFirst)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [TopologicalSpace A]
  [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] in
private theorem smooth_det {Q : Patch (ℝ × E) G} (b : Basis Slot ℝ (ℝ × E))
    {m : Slot → (ℝ × E) × G → ℝ × E} (h : ∀ i, Q.Smooth (m i)) :
    Q.Smooth (fun q => b.det (fun i => m i q)) := by
  change ContDiffOn ℝ ∞ _ Q.R
  simp only [Basis.det_apply,Matrix.det_apply,Basis.toMatrix_apply]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.const_smul _ (contDiffOn_prod fun i _ => ?_)
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp_contDiffOn (h i)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedSpace ℝ G] in
private theorem tendsto_base {χ : OpenPartialHomeomorph M E} {p : ℝ × M} (hx : p.2 ∈ χ.source)
    {S : Set ((ℝ × E) × G)} (hS : ∀ q ∈ S, q.1.1 ∈ J.carrier) (ξ : G) :
    Tendsto (base χ) (𝓝[S] (coords χ p,ξ)) (𝓝[J.carrier ×ˢ univ] p) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h₁ : ContinuousAt (fun q : (ℝ × E) × G => q.1.1) (coords χ p,ξ) := by fun_prop
    have h₂ : ContinuousAt (fun q : (ℝ × E) × G => χ.symm q.1.2) (coords χ p,ξ) :=
      ContinuousAt.comp (f := fun q : (ℝ × E) × G => q.1.2) (g := χ.symm)
        (χ.continuousAt_symm (χ.map_source hx)) (by fun_prop)
    have h := (h₁.prodMk h₂).tendsto.mono_left (nhdsWithin_le_nhds (s := S))
    have he : ((coords χ p,ξ).1.1,χ.symm (coords χ p,ξ).1.2) = p := base_coords hx ξ
    rwa [he] at h
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact ⟨hS q hq,mem_univ _⟩

/-- In a vacuum the component `σ` is jointly smooth up to the included endpoints. -/
theorem joint_sigma (hv : D.Vacuum) (o : D.Oriented) : P.JointFunction (P.sigma o) := by
  intro χ hχ ψ hψ q₀ hq₀
  obtain ⟨p₀,θ₀,hp,hx,hθ,rfl⟩ := P.of_chart hq₀
  let Q := P.optics hχ hψ
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ.2 (o.fibre p₀)
  let X₀ := frame χ p₀ (b 1)
  let Y₀ := frame χ p₀ (b 2)
  let X := fun q => Q.proj q X₀
  let Y := fun q => Q.proj q Y₀
  have hX : Q.Smooth X := LocalOptics.smooth_proj.at X₀
  have hY : Q.Smooth Y := LocalOptics.smooth_proj.at Y₀
  obtain ⟨s,hs⟩ := volume_near o hχ hp hx
  let m : Slot → (ℝ × E) × G → ℝ × E := ![Q.Tq,Q.N,X,Y]
  let w := fun q : (ℝ × E) × G => s * (D.density o.basis χ q.1 *
    (timeFirst o.basis).det (fun i => m i q))
  have hw : Q.Smooth w := by
    refine (Patch.Smooth.const s).mul (Patch.Smooth.mul (.lift (D.smooth_density o.basis hχ))
      (smooth_det _ fun i => ?_))
    fin_cases i
    · exact LocalOptics.smooth_Tq
    · exact LocalOptics.smooth_N
    · exact hX
    · exact hY
  have hF : Q.Smooth (fun q => Q.four q.1 (X q) (Y q) (Q.B q) (Q.L q)) :=
    LocalOptics.smooth_four hX hY LocalOptics.smooth_B LocalOptics.smooth_L
  -- the projected vectors at a point near `p₀`
  have hvec {p : ℝ × M} {θ : A} (hp' : p.1 ∈ J.carrier) (hx' : p.2 ∈ χ.source)
      (hθ' : θ ∈ ψ.source ∩ O) (Z : ℝ × E) : Q.proj (coords χ p,ψ θ) Z =
        frame χ p (P.proj p θ ((frame χ p).inverse Z)) := by
    have h := (P.jet_chart hχ hψ hp' hx' hθ').proj ((frame χ p).inverse Z)
    rw [frame_inverse hχ hx'] at h
    exact h.symm
  have hvol {p : ℝ × M} {θ : A} (hp' : p.1 ∈ J.carrier) (hx' : p.2 ∈ χ.source)
      (hθ' : θ ∈ ψ.source ∩ O) (h : ∀ v : Slot → ℝ × E, D.volume o p v =
        s * (D.density o.basis χ (coords χ p) * (timeFirst o.basis).det (frame χ p ∘ v))) :
      w (coords χ p,ψ θ) = D.volume o p ![D.T p,P.N p θ,P.proj p θ ((frame χ p).inverse X₀),
        P.proj p θ ((frame χ p).inverse Y₀)] := by
    rw [h]
    change s * (_ * (timeFirst o.basis).det _) = _
    congr 3
    funext i
    fin_cases i
    · exact (P.jet_chart hχ hψ hp' hx' hθ').T.symm
    · exact (P.jet_chart hχ hψ hp' hx' hθ').N.symm
    · exact hvec hp' hx' hθ' X₀
    · exact hvec hp' hx' hθ' Y₀
  have key : ∀ᶠ q in 𝓝[Q.R] (coords χ p₀,ψ θ₀), Q.four q.1 (X q) (Y q) (Q.B q) (Q.L q) =
      2 * w q * functionIn χ ψ (P.sigma o) q := by
    have ht := tendsto_base (J := J) hx (S := Q.R) (fun q hq => hq.1.1.1) (ψ θ₀)
    filter_upwards [ht.eventually hs,self_mem_nhdsWithin] with q h hq
    obtain ⟨p,θ,hp',hx',hθ',rfl⟩ := P.of_chart hq
    have hc : base χ (coords χ p,ψ θ) = p := base_coords hx' (ψ θ)
    rw [hc] at h
    have hL := P.laws hp' hθ'.2
    have h₁ := P.L_chart hχ hψ hp' hx' hθ'
    have h₂ : Q.B (coords χ p,ψ θ) = frame χ p (P.B p θ) :=
      (P.jet_chart hχ hψ hp' hx' hθ').B.symm
    have h₃ := sigma_pair (P := P) hp' hθ'.2 hv o (X := P.proj p θ ((frame χ p).inverse X₀))
      (Y := P.proj p θ ((frame χ p).inverse Y₀)) (hL.proj_proj _) (hL.proj_proj _)
    rw [functionIn,hc,ψ.left_inv hθ'.1,hvol hp' hx' hθ' h,← h₃,h₂,
      show X (coords χ p,ψ θ) = _ from hvec hp' hx' hθ' X₀,
      show Y (coords χ p,ψ θ) = _ from hvec hp' hx' hθ' Y₀]
    change Q.four _ _ _ _ ((P.optics hχ hψ).L (coords χ p,ψ θ)) = _
    rw [h₁]
    exact four_optics hψ hχ hp' hx' _ _ _ _
  have hw₀ : w (coords χ p₀,ψ θ₀) = 1 := by
    have h := hs.self_of_nhdsWithin ⟨hp,mem_univ _⟩
    have he := hb.at hp hθ.2
    have h₁ : P.proj p₀ θ₀ (b 1) = b 1 := by
      rw [proj_at hp hθ.2]
      exact he.screen 0
    have h₂ : P.proj p₀ θ₀ (b 2) = b 2 := by
      rw [proj_at hp hθ.2]
      exact he.screen 1
    rw [hvol hp hx hθ h,inverse_frame hχ hx,inverse_frame hχ hx,h₁,h₂]
    exact hb.positive
  have h2 : 2 * w (coords χ p₀,ψ θ₀) ≠ 0 := by rw [hw₀]; norm_num
  have hne : ∀ᶠ q in 𝓝[Q.R] (coords χ p₀,ψ θ₀), 2 * w q ≠ 0 :=
    (continuousWithinAt_const.mul (hw _ hq₀).continuousWithinAt).tendsto.eventually_ne h2
  have h := ContDiffWithinAt.div (hF _ hq₀) (contDiffWithinAt_const.mul (hw _ hq₀)) h2
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [key,hne] with q h₁ h₂
    exact eq_div_of_mul_eq h₂ ((mul_comm _ _).trans h₁.symm)
  · exact eq_div_of_mul_eq h2 ((mul_comm _ _).trans (key.self_of_nhdsWithin hq₀).symm)

theorem joint_alpha : P.JointTensor (fun p θ => two (P.alpha p θ)) :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_alpha hψ hθ⟩

theorem joint_beta : P.JointTensor (fun p θ => one (P.beta p θ)) :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_beta hψ hθ⟩

theorem joint_rho : P.JointFunction P.rho := .of fun _ hψ => ⟨_,fun _ hθ => comp_rho hψ hθ⟩

end Curvature.Optical.AngularGeometry.PositivePhase
