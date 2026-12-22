import Curvature.Dispersive.Rays.Datum
import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.AngularGeometry.TensorLength
import Curvature.Optical.PhaseSlab.Weak

/-!
# The tuples of the transported exterior datum

Definition `st:fd152-3:fields`, the tuples `𝒞`, `𝓜` and `𝓔` with their Cartesian entries and
lengths. Every member is a covariant screen tensor, extended by the projection in all slots. Its
Cartesian length is the Euclidean square sum and its screen length uses the induced metric. All
entries are jointly smooth with local extensions at the caps, so the values there are the limits
from inside.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Dispersive.Rays

open Angular (Space Sphere ChartPlane)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.NormalData (Event Sign)
open Chart (Form)

section Lengths

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {r : ℕ} {e : Fin 2 → ℝ × E}

/-- The length with the induced metric in each slot of a screen tensor is the square sum over any
orthonormal frame of the screen. -/
theorem size_screen (he : ScreenFrame P p θ e) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    {F : (ℝ × E) [×r]→L[ℝ] ℝ} (hF : pull (P.proj p θ) F = F) :
    size D p F = frameLength e F := by
  obtain ⟨b,h0,h1,h2,h3,hb⟩ := he.extend P hp hθ
  have hl := P.laws hp hθ
  let ι : (Fin r → Fin 2) → Fin r → Fin 4 := fun I i => Fin.natAdd 2 (I i)
  have hι : Function.Injective ι := fun I I' h => funext fun i =>
    Fin.natAdd_injective 2 2 (congrFun h i)
  refine (sq_eq_sq₀ (size_nonneg D F) (frameLength_nonneg e F)).mp ?_
  rw [size_sq D hp hb,frameLength_sq]
  refine (Fintype.sum_of_injective ι hι _ _ (fun I hI => ?_) fun I => ?_).symm
  · obtain ⟨i,hi⟩ : ∃ i, I i = 0 ∨ I i = 1 := by
      by_contra hn
      push Not at hn
      refine hI ⟨fun i => (I i).subNat 2 ?_,funext fun i => ?_⟩
      · have := hn i
        omega
      · exact Fin.natAdd_subNat_cast _
    have hz : P.proj p θ (b (I i)) = 0 := by
      rcases hi with hi | hi <;> rw [hi]
      · exact h0 ▸ hl.proj_T
      · exact h1 ▸ hl.proj_N
    rw [← hF,pull_apply]
    have h : F (fun i => P.proj p θ (b (I i))) = 0 := F.map_coord_zero i hz
    rw [h]
    simp
  · have h : (fun i => b (ι I i)) = e ∘ I := funext fun i => by
      change b (Fin.natAdd 2 (I i)) = e (I i)
      generalize I i = B
      fin_cases B
      · exact h2
      · exact h3
    rw [h,Real.norm_eq_abs,sq_abs]

/-! ### Extension by the projection -/

omit [FiniteDimensional ℝ E] in
private theorem pull_one {Q : ℝ × E →L[ℝ] ℝ × E} {a : (ℝ × E) →L[ℝ] ℝ} (h : ∀ X, a (Q X) = a X) :
    pull Q (one a) = one a := ContinuousMultilinearMap.ext fun _ => h _

omit [FiniteDimensional ℝ E] in
private theorem pull_two {Q : ℝ × E →L[ℝ] ℝ × E} {a : Form (ℝ × E)}
    (h : ∀ X Y, a (Q X) (Q Y) = a X Y) : pull Q (two a) = two a :=
  ContinuousMultilinearMap.ext fun _ => h _ _

private theorem pull_DP (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (X : ℝ × E) :
    pull (P.proj p θ) (P.DP θ F p X) = P.DP θ F p X := ContinuousMultilinearMap.ext fun m => by
  change P.DP θ F p X (fun i => P.proj p θ (m i)) = P.DP θ F p X m
  exact congrArg (D.covT p (fun p' => pull (P.proj p' θ) (F p')) X)
    (funext fun i => (P.laws hp hθ).proj_proj (m i))

private theorem pull_nablaP (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) :
    pull (P.proj p θ) (nablaP P θ F p) = nablaP P θ F p := ContinuousMultilinearMap.ext fun m => by
  have h : (fun i => P.proj p θ (m i)) =
      Fin.cons (P.proj p θ (m 0)) (fun i => P.proj p θ (Fin.tail m i)) :=
    (Fin.cons_self_tail _).symm
  have h₁ : P.proj p θ (P.proj p θ (m 0)) = P.proj p θ (m 0) := (P.laws hp hθ).proj_proj _
  rw [pull_apply,h,nablaP_apply,h₁]
  conv_rhs => rw [← Fin.cons_self_tail m,nablaP_apply]
  exact DFunLike.congr_fun (pull_DP hp hθ F _) (Fin.tail m)

private theorem proj_twice (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (X : ℝ × E) :
    P.proj p θ (P.proj p θ X) = P.proj p θ X := (P.laws hp hθ).proj_proj X

private theorem pull_alpha (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    pull (P.proj p θ) (two (P.alpha p θ)) = two (P.alpha p θ) := pull_two fun X Y => by
  rw [PositivePhase.alpha,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.bilinearComp_apply,proj_twice hp hθ,proj_twice hp hθ]

private theorem pull_beta (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    pull (P.proj p θ) (one (P.beta p θ)) = one (P.beta p θ) := pull_one fun X => by
  rw [PositivePhase.beta,smul_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply _ (P.proj p θ),proj_twice hp hθ]

private theorem pull_betaBar (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    pull (P.proj p θ) (one (betaBar P p θ)) = one (betaBar P p θ) := pull_one fun X => by
  rw [betaBar_apply,betaBar_apply,proj_twice hp hθ]

private theorem pull_dTau (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    pull (P.proj p θ) (one (dTau P p θ)) = one (dTau P p θ) := pull_one fun X => by
  rw [dTau_apply,dTau_apply,proj_twice hp hθ]

private theorem pull_chi (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    pull (P.proj p θ) (two (P.jet p θ).chi) = two (P.jet p θ).chi := pull_two fun X Y => by
  have h (X) : (P.jet p θ).proj (P.proj p θ X) = (P.jet p θ).proj X := proj_twice hp hθ X
  rw [Jet.chi,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h,h]

end Lengths

/-- The Cartesian coordinate vector `∂_i` of the slices. -/
def axis (i : Fin 3) : ℝ × Space := (0,EuclideanSpace.single i 1)

/-- A tuple of covariant tensor fields of any ranks, depending on the angle. -/
abbrev Fields := List (Σ r : ℕ, Event → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ)

/-- The sum of the lengths of the members of a tuple. -/
def Fields.total (F : Fields) (ℓ : ∀ r, ((ℝ × Space) [×r]→L[ℝ] ℝ) → ℝ) (p : Event) (θ : Sphere) :
    ℝ := (F.map fun f => ℓ f.1 (f.2 p θ)).sum

/-- The sum of the Euclidean square-sum lengths of the Cartesian arrays. -/
def Fields.cartesian (F : Fields) : Event → Sphere → ℝ := F.total fun _ => frameLength axis

/-- The sum of the lengths for the metric which `g` induces on each screen slot. -/
def Fields.screen {J : Time.Domain} (F : Fields) (D : NormalSlab J Space Space) (p : Event) :
    Sphere → ℝ := F.total (fun _ => size D p) p

namespace TransportedDatum

variable {S : ℝ} (D : TransportedDatum S) (o : D.slab.Oriented) (σ : Sign)

/-! ### The tuples -/

/-- The second form `χ` as a tensor. -/
def chi (p : Event) (θ : Sphere) : (ℝ × Space) [×2]→L[ℝ] ℝ := two ((D.phase σ).jet p θ).chi

/-- The torsion `ζ` as a tensor. -/
def zeta (p : Event) (θ : Sphere) : (ℝ × Space) [×1]→L[ℝ] ℝ := one ((D.phase σ).jet p θ).zeta

/-- The curvatures `𝒞 = (α,β,ρ,ς,β̲)`, for a spacetime orientation. -/
def curvatures : Fields :=
  [⟨2,fun p θ => two ((D.phase σ).alpha p θ)⟩,⟨1,fun p θ => one ((D.phase σ).beta p θ)⟩,
    ⟨0,fun p θ => scalar _ ((D.phase σ).rho p θ)⟩,
    ⟨0,fun p θ => scalar _ ((D.phase σ).sigma o p θ)⟩,
    ⟨1,fun p θ => one (betaBar (D.phase σ) p θ)⟩]

/-- The measured fields `𝓜 = (χ,ζ,d_Pτ,μ,Bb)`. -/
def measured : Fields :=
  [⟨2,D.chi σ⟩,⟨1,D.zeta σ⟩,⟨1,fun p θ => one (dTau (D.phase σ) p θ)⟩,
    ⟨0,fun p θ => scalar _ (mu (D.phase σ) p θ)⟩,⟨0,fun p θ => scalar _ (Bb (D.phase σ) p θ)⟩]

/-- The first jets `𝓔 = (χ,ζ,∇_Pχ,∇_Pζ,∇_L^Pχ,∇_L^Pζ)`. -/
def jets : Fields :=
  [⟨2,D.chi σ⟩,⟨1,D.zeta σ⟩,⟨3,fun p θ => nablaP (D.phase σ) θ (fun q => D.chi σ q θ) p⟩,
    ⟨2,fun p θ => nablaP (D.phase σ) θ (fun q => D.zeta σ q θ) p⟩,
    ⟨2,fun p θ => nablaL (D.phase σ) θ (fun q => D.chi σ q θ) p⟩,
    ⟨1,fun p θ => nablaL (D.phase σ) θ (fun q => D.zeta σ q θ) p⟩]

/-- The coefficients `(d,κ̄,τ,ν)`. -/
def coefficients : Fields :=
  [⟨0,fun p θ => scalar _ ((D.phase σ).jet p θ).d⟩,⟨1,fun p θ => one ((D.phase σ).jet p θ).U⟩,
    ⟨0,fun p θ => scalar _ (tau (D.phase σ) p θ)⟩,⟨0,fun p θ => scalar _ ((D.phase σ).jet p θ).nu⟩]

/-- All fields of the definition. -/
def fields : Fields := D.curvatures o σ ++ D.measured σ ++ D.jets σ ++ D.coefficients σ

/-- The frame `(T,∂_1,∂_2,∂_3)`. -/
def axes (p : Event) : Fin 4 → ℝ × Space := Fin.cons (D.slab.T p) axis

/-- The entries of the spacetime curvature in the frame `(T,∂_1,∂_2,∂_3)`. -/
def riemann (p : Event) (I : Fin 4 → Fin 4) : ℝ :=
  D.slab.four p (D.axes p (I 0)) (D.axes p (I 1)) (D.axes p (I 2)) (D.axes p (I 3))

/-! ### Smoothness up to the caps -/

theorem joint_fields : ∀ f ∈ D.fields o σ, (D.phase σ).JointTensor f.2 := by
  have h₁ : (D.phase σ).JointTensor (D.chi σ) := joint_chi
  have h₂ : (D.phase σ).JointTensor (D.zeta σ) := joint_zeta
  simp only [fields,curvatures,measured,jets,coefficients,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨PositivePhase.joint_alpha,PositivePhase.joint_beta,joint_scalar PositivePhase.joint_rho,
    joint_scalar (PositivePhase.joint_sigma D.vacuum o),joint_betaBar,h₁,h₂,joint_dTau,
    joint_scalar joint_mu,joint_scalar joint_Bb,h₁,h₂,joint_nablaP h₁,joint_nablaP h₂,
    joint_nablaL h₁,joint_nablaL h₂,joint_scalar joint_d,joint_kappaBar,joint_scalar joint_tau,
    joint_scalar joint_nu⟩

/-- The Cartesian entries of all fields are jointly smooth, with local extensions at the caps. -/
theorem smooth_entries : ∀ f ∈ D.fields o σ, ∀ I : Fin f.1 → Fin 3,
    (D.phase σ).JointFunction (fun p θ => f.2 p θ (axis ∘ I)) := fun f hf _ =>
  joint_eval (D.joint_fields o σ f hf) fun _ => joint_const _

theorem smooth_riemann (I : Fin 4 → Fin 4) :
    (D.phase σ).JointFunction (fun p _ => D.riemann p I) := by
  have h (i : Fin 4) : (D.phase σ).JointVector (fun p _ => D.axes p i) :=
    Fin.cases joint_T (fun _ => joint_const _) i
  exact joint_four (h _) (h _) (h _) (h _)

/-! ### Screen slots -/

/-- Every slot of every field is extended by the projection. -/
theorem projected_fields {p : Event} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) : ∀ f ∈ D.fields o σ,
    pull ((D.phase σ).proj p θ) (f.2 p θ) = f.2 p θ := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hl := (D.phase σ).laws hp hθ
  have h₁ : pull ((D.phase σ).proj p θ) (D.chi σ p θ) = D.chi σ p θ := pull_chi hp hθ
  have h₂ : pull ((D.phase σ).proj p θ) (D.zeta σ p θ) = D.zeta σ p θ := pull_one hl.zeta_proj
  have h₃ : pull ((D.phase σ).proj p θ) (one ((D.phase σ).jet p θ).U) =
    one ((D.phase σ).jet p θ).U := pull_one hl.U_proj
  have h₀ (c : ℝ) : pull ((D.phase σ).proj p θ) (scalar (ℝ × Space) c) = scalar (ℝ × Space) c :=
    ContinuousMultilinearMap.ext fun _ => rfl
  simp only [fields,curvatures,measured,jets,coefficients,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨pull_alpha hp hθ,pull_beta hp hθ,h₀ _,h₀ _,pull_betaBar hp hθ,h₁,h₂,pull_dTau hp hθ,h₀ _,
    h₀ _,h₁,h₂,pull_nablaP hp hθ _,pull_nablaP hp hθ _,pull_DP hp hθ _ _,pull_DP hp hθ _ _,h₀ _,h₃,
    h₀ _,h₀ _⟩

/-- The screen length of a tuple is the sum of the square-sum lengths in any orthonormal frame of
the screen, so every slot carries the metric induced by `g`. -/
theorem screen_eq {F : Fields} (hF : F ⊆ D.fields o σ) {p : Event} (hp : p.1 ∈ Icc 0 S)
    {θ : Sphere} {e : Fin 2 → ℝ × Space} (he : ScreenFrame (D.phase σ) p θ e) :
    F.screen D.slab p θ = F.total (fun _ => frameLength e) p θ :=
  congrArg List.sum (List.map_congr_left fun f hf =>
    size_screen he hp (mem_univ θ) (D.projected_fields o σ hp θ f (hF hf)))

end TransportedDatum
end Curvature.Dispersive.Rays
