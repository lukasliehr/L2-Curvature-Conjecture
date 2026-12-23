import Curvature.Optical.Buffer.Frame
import Curvature.Optical.Buffer.FaceSuprema
import Curvature.Optical.Buffer.Preparation
import Curvature.Optical.MassiveShear.ShearRow
import Curvature.Optical.MassiveShear.Split

/-!
# Localized prepared data and their face norms

This is `st:fm116-2:prepared-localization`. A prepared family and a buffer input have the same slab,
phase and size, so the buffer input is defined by the fields of the family. The split of the shear
is used in the buffer and the shear itself outside of it. The split is determined at every point,
since the faces cover the slab. Tensors at different angles are compared in the spatial
orthonormal frame of the buffer, and on the screen this gives the fibre length.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space ChartPlane)
open Bel.Null (Index)
open Buffer (BufferInput BufferSlab SliceFrame Step)
open Heat.Parameter (Time)
open PhaseSlab (chiHat face slabVolume)
open Sharp (X)

/-! ### The split is determined at every point -/

section Extension

variable {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ] {r : ℕ}

/-- Tensors with the same values on a family agree on its linear combinations. -/
theorem family_ext {T T' : V [×r]→L[ℝ] ℝ} {e : κ → V}
    (h : ∀ w : Fin r → κ, T (fun i => e (w i)) = T' fun i => e (w i)) (c : Fin r → κ → ℝ) :
    T (fun i => ∑ a, c i a • e a) = T' fun i => ∑ a, c i a • e a := by
  rw [T.map_sum,T'.map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [T.map_smul_univ,T'.map_smul_univ,h]

end Extension

section Screen

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {r : ℕ} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Index → ℝ × E}
    (h : P.ScreenPair p θ e)
include hp hθ h

/-- Screen tensors with the same components in an orthonormal pair are equal. -/
theorem screen_ext {T T' : (ℝ × E) [×r]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T)
    (hT' : AngularGeometry.pull (P.proj p θ) T' = T')
    (he : ∀ w : Fin r → Index, T (fun i => e (w i)) = T' fun i => e (w i)) : T = T' := by
  ext m
  rw [← hT,← hT',pull_apply,pull_apply]
  simp only [h.proj hp hθ]
  exact family_ext he fun i a => D.metric p (m i) (e a)

end Screen

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ} {D : Prepared K T prof S h η}

variable (D) in
/-- Every point of the slab lies on the face through its label. -/
theorem exists_label {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    ∃ y : X, (D.face (D.phase.u (p.1,p.2,θ)) θ).Φ (p.1,y) = p := by
  obtain ⟨⟨t,y⟩,-,he⟩ := (D.face (D.phase.u (p.1,p.2,θ)) θ).bijective.surjOn ⟨hp,rfl⟩
  have ht : t = p.1 := congrArg Prod.fst he
  subst ht
  exact ⟨y,he⟩

section Unique

variable {U U' : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z Z' : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} {v : ℝ} {θ : Sphere} {z : ℝ × X}

/-- The tensor components of the pair `(X,V)`. -/
theorem Split.components_fst (H : D.Split U Z) (hz : z ∈ ClosedData.cylinder 0 S X) (a c : Fin 2) :
    (D.components v θ U Z z).ofLp.1.val ![a,c] =
      (U ((D.face v θ).Φ z) θ ![(D.face v θ).E z a,(D.face v θ).E z c] : ℂ) := by
  have h₀ : ((D.face v θ).tensorPart 0 z).val ![a,c] = 0 := by
    change Massive.stfProject ℂ (WithLp.toLp 2 fun w => ((D.face v θ).comp 0 z w : ℂ)) ![a,c] = 0
    rw [Massive.stfProject_apply]
    simp [Face.comp_apply]
  have h₁ := (D.face v θ).tensorPart_apply hz (U := fun p => U p θ) (H.screen₂ _ hz.1 θ)
    (H.traceFree _ hz.1 θ) a c
  change ((D.face v θ).tensorPart (fun p => U p θ) z).val ![a,c] -
    Complex.I * ((D.face v θ).tensorPart 0 z).val ![a,c] = _
  rw [h₀,mul_zero,sub_zero,h₁]

/-- The covector components of the pair `(X,V)` with `V = -iZ`. -/
theorem components_snd (a : Fin 2) : (D.components v θ U Z z).ofLp.2 a =
    -Complex.I * (Z ((D.face v θ).Φ z) θ ![(D.face v θ).E z a] : ℂ) := by
  have h₀ : (D.face v θ).covectorPart 0 z a = 0 := by
    rw [Face.covectorPart_apply]
    simp
  have h₁ := (D.face v θ).covectorPart_apply (V := fun p => Z p θ) (z := z) a
  change (D.face v θ).covectorPart 0 z a -
    Complex.I * (D.face v θ).covectorPart (fun p => Z p θ) z a = _
  rw [h₀,h₁,zero_sub,neg_mul]

/-- The fields of the split are unique on the slab, the caps included. -/
theorem Split.unique (H : D.Split U Z) (H' : D.Split U' Z') {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
    (θ : Sphere) : U p θ = U' p θ ∧ Z p θ = Z' p θ := by
  obtain ⟨y,hy⟩ := D.exists_label hp θ
  generalize D.phase.u (p.1,p.2,θ) = v at hy
  have hz : (p.1,y) ∈ ClosedData.cylinder 0 S X := ⟨hp,mem_univ _⟩
  have he := congrFun ((H.represents v θ ⟨p.1,hp⟩).unique (H'.represents v θ ⟨p.1,hp⟩)) y
  have hs := (D.face v θ).screenPair hz
  have h₁ (a c : Fin 2) := (H.components_fst hz a c).symm.trans
    ((congrArg (fun w : Massive.W₂ => w.ofLp.1.val ![a,c]) he).trans (H'.components_fst hz a c))
  have h₂ (a : Fin 2) := (components_snd (D := D) (Z := Z) (U := U) (v := v) (θ := θ)
    (z := (p.1,y)) a).symm.trans ((congrArg (fun w : Massive.W₂ => w.ofLp.2 a) he).trans
      (components_snd (D := D) (Z := Z') (U := U') a))
  rw [← hy]
  refine ⟨screen_ext hz.1 (mem_univ θ) hs (H.screen₂ ((D.face v θ).Φ (p.1,y)) hz.1 θ)
      (H'.screen₂ ((D.face v θ).Φ (p.1,y)) hz.1 θ) fun w => ?_,
    screen_ext hz.1 (mem_univ θ) hs (H.screen₁ ((D.face v θ).Φ (p.1,y)) hz.1 θ)
      (H'.screen₁ ((D.face v θ).Φ (p.1,y)) hz.1 θ) fun w => ?_⟩
  · have hw : (fun i => (D.face v θ).E (p.1,y) (w i)) =
        ![(D.face v θ).E (p.1,y) (w 0),(D.face v θ).E (p.1,y) (w 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    exact Complex.ofReal_injective (h₁ (w 0) (w 1))
  · have hw : (fun i => (D.face v θ).E (p.1,y) (w i)) = ![(D.face v θ).E (p.1,y) (w 0)] := by
      funext i
      fin_cases i
      rfl
    rw [hw]
    exact Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) (h₂ (w 0)))

end Unique

end Prepared

/-! ### The spatial frame and the fibre length -/

section Spatial

variable {S : ℝ} {G : Geometry S} (F : SliceFrame G.slab) {r : ℕ}

/-- The length of the components of a tensor in the angle-independent spatial frame. -/
def spatialLength (p : ℝ × Space) (T : (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ :=
  frameLength (fun i => ((0:ℝ),F.E i p)) T

/-- On screen tensors the length in the spatial frame is the fibre length of the screen. -/
theorem spatialLength_screen {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) {θ : Sphere}
    {T : (ℝ × Space) [×r]→L[ℝ] ℝ} (hT : AngularGeometry.pull (G.phase.proj p θ) T = T) :
    spatialLength F p T = G.phase.size p θ T := by
  obtain ⟨e,he,hproj,hfix⟩ := exists_pair (P := G.phase) hp (mem_univ θ)
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  have h₀ : spatialLength F p T =
      frameLength (fun i => G.phase.proj p θ ((0:ℝ),F.E i p)) T := by
    rw [spatialLength,frameLength_eq,frameLength_eq]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) ?_)
    exact (DFunLike.congr_fun hT _).symm
  rw [h₀,he.size hp (mem_univ θ)]
  refine frameLength_congr (fun U => ?_) T
  have ht (a : Index) : (e a).1 = 0 := by
    rw [← hfix a]
    exact proj_horizontal hp (mem_univ θ) (e a)
  have hs (a : Index) (i : Fin 3) : G.slab.metric p ((0:ℝ),F.E i p) (e a) = c.repr (e a).2 i := by
    rw [PhaseSlab.metric_slice,← hc i,← ho.coord]
    simp only [mul_zero,zero_mul,zero_add]
    exact PhaseSlab.slice_symm G.slab hp _ _
  have hw (a d : Index) : ∑ i, G.slab.metric p ((0:ℝ),F.E i p) (e a) *
      G.slab.metric p ((0:ℝ),F.E i p) (e d) = if a = d then 1 else 0 := by
    simp only [hs]
    rw [← he.pair a d,PhaseSlab.metric_slice,ht a,mul_zero,zero_mul,zero_add]
    exact (ho.bilinear _ _).symm
  have h₁ := hw 0 0
  have h₂ := hw 0 1
  have h₃ := hw 1 1
  simp only [Fin.sum_univ_three] at h₁ h₂ h₃ ⊢
  simp only [hproj,Fin.sum_univ_two,map_add,map_smul,smul_eq_mul]
  simp only [if_true,zero_ne_one,if_false] at h₁ h₂ h₃
  linear_combination U (e 0)^2 * h₁ + 2 * U (e 0) * U (e 1) * h₂ + U (e 1)^2 * h₃

end Spatial

namespace Geometry

variable {S : ℝ}

/-- The comparison bounds of a buffer input for the lapse and the metric of a prepared family. -/
structure Comparison (G : Geometry S) (Λ : ℝ) : Prop where
  one : 1 ≤ Λ
  lapse : ∀ t ∈ Icc 0 S, ∀ x, G.slab.n (t,x) ∈ Icc (1/2 : ℝ) 1
  lower : ∀ t ∈ Icc 0 S, ∀ x v : Space, Λ⁻¹ * ‖v‖^2 ≤ G.slab.slice (t,x) v v
  upper : ∀ t ∈ Icc 0 S, ∀ x v : Space, G.slab.slice (t,x) v v ≤ Λ * ‖v‖^2

/-- The slab of a prepared family as the slab of a buffer input. -/
def Comparison.base {G : Geometry S} {Λ : ℝ} (H : G.Comparison Λ) : BufferSlab S Λ where
  toOpticalSlab := G.toOpticalSlab
  S_le := G.le_one
  one_le_Λ := H.one
  vacuum := G.vacuum
  maximal := G.maximal
  lapse := H.lapse
  lower := H.lower
  upper := H.upper

end Geometry

/-- `st:fm116-2:prepared-localization`. Localized prepared data with the comparison number `K` and
the profiles `prof` of the prepared family, the profile `φ` of the cutoff, the constants `Λ`, `A`,
`I₀`, `C`, the radius `R` of the buffer input and the exterior constant `Cₑ`. The fields of the
buffer input on the slab, the phase and the size of the prepared family are supplied together with
the split `(X,V)` of its shear, with `U = X` and `Z = iV`. -/
structure Localized {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) (φ : Step)
    (S h η Λ A I₀ C R Cₑ : ℝ) extends Prepared K T prof S h η where
  comparison : toGeometry.Comparison Λ
  charts : comparison.base.Charts A
  aligned : comparison.base.Aligned (1/50) I₀
  frame : SliceFrame slab
  one_le_C : 1 ≤ C
  frame_small : ⨆ t ∈ Icc 0 S, frame.total t ≤ ENNReal.ofReal (C*η)
  one_le_R : 1 ≤ R
  U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ
  Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ
  split : toPrepared.Split U Z
  one_le_Cₑ : 1 ≤ Cₑ
  exterior_shear : ∀ t ∈ Icc 0 S, ∀ x, R ≤ ‖x‖ → ∀ θ,
    toGeometry.mag θ (fun p => two (chiHat phase p θ)) (t,x) ≤ Cₑ * η

namespace Localized

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {φ : Step}
    {S h η Λ A I₀ C R Cₑ : ℝ} (L : Localized T prof φ S h η Λ A I₀ C R Cₑ)

include L in
theorem R_pos : 0 < R := zero_lt_one.trans_le L.one_le_R

/-- The buffer input of localized data. Its cutoff is `ι(x) = φ(|x|/R - 1)`. -/
def buffer : BufferInput S Λ A I₀ C η R where
  toBufferSlab := L.comparison.base
  charts := L.charts
  aligned := L.aligned
  frame := L.frame
  one_le_C := L.one_le_C
  eta_nonneg := L.size.1
  small := L.frame_small
  one_le_R := L.one_le_R
  ι := φ.cut R 1
  ι_smooth := φ.cut_smooth L.R_pos one_pos
  ι_radial := φ.cut_radial
  ι_one x hx := φ.cut_one L.R_pos (by rwa [one_mul])
  ι_zero x hx := φ.cut_zero L.R_pos (by rwa [one_add_one_eq_two])

/-- The prepared family and the buffer input share the slab and the phase. -/
theorem buffer_shared : L.buffer.toOpticalSlab = L.toOpticalSlab := rfl

/-- The support of the cutoff lies in the ball of radius `3R`. -/
theorem cut_support : tsupport L.buffer.ι ⊆ Metric.ball 0 (3*R) := by
  have h : Function.support L.buffer.ι ⊆ Metric.closedBall 0 (2*R) := fun x hx => by
    rw [mem_closedBall_zero_iff]
    by_contra hn
    exact hx (L.buffer.ι_zero x (not_le.mp hn).le)
  refine (closure_minimal h Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball ?_)
  linarith [L.R_pos]

/-- The localized bounded part `X° = ιX + (1-ι)χ̂`. -/
def bounded (p : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  L.buffer.ι p.2 • L.U p θ + (1 - L.buffer.ι p.2) • two (chiHat L.phase p θ)

/-- The localized remainder `Y° = ιY` with `Y = χ̂ - X`. -/
def rest (p : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  L.buffer.ι p.2 • L.residual L.U p θ

variable {L} {p : ℝ × Space} {θ : Sphere}

theorem bounded_add_rest : L.bounded p θ + L.rest p θ = two (chiHat L.phase p θ) := by
  rw [bounded,rest,Geometry.residual]
  module

/-- Inside the buffer the localized fields are the fields of the split. -/
theorem inside (hx : ‖p.2‖ ≤ R) : L.bounded p θ = L.U p θ ∧ L.rest p θ = L.residual L.U p θ := by
  rw [bounded,rest,L.buffer.ι_one _ hx,sub_self,zero_smul,one_smul,one_smul,add_zero]
  exact ⟨rfl,rfl⟩

/-- Outside of the buffer the shear is not split. -/
theorem outside (hx : 2*R ≤ ‖p.2‖) : L.bounded p θ = two (chiHat L.phase p θ) ∧ L.rest p θ = 0 := by
  rw [bounded,rest,L.buffer.ι_zero _ hx,zero_smul,sub_zero,one_smul,zero_add,zero_smul]
  exact ⟨rfl,rfl⟩

variable (L) in
/-- The localized fields are extended by projection onto the screen. -/
theorem screen (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    AngularGeometry.pull (L.phase.proj p θ) (L.bounded p θ) = L.bounded p θ ∧
      AngularGeometry.pull (L.phase.proj p θ) (L.rest p θ) = L.rest p θ := by
  have h₁ := L.split.screen₂ p hp θ
  have h₂ := (chiHat_screen L.phase).screen p hp θ (mem_univ θ)
  have h (a b : ℝ) (T T' : (ℝ × Space) [×2]→L[ℝ] ℝ)
      (hT : AngularGeometry.pull (L.phase.proj p θ) T = T)
      (hT' : AngularGeometry.pull (L.phase.proj p θ) T' = T') :
      AngularGeometry.pull (L.phase.proj p θ) (a • T + b • T') = a • T + b • T' := by
    ext m
    have e₁ := DFunLike.congr_fun hT m
    have e₂ := DFunLike.congr_fun hT' m
    rw [pull_apply] at e₁ e₂ ⊢
    simp only [add_apply,smul_apply,e₁,e₂]
  refine ⟨h _ _ _ _ h₁ h₂,?_⟩
  have h₃ := h (L.buffer.ι p.2) (-L.buffer.ι p.2) _ _ h₂ h₁
  have h₄ : L.rest p θ = L.buffer.ι p.2 • two (chiHat L.phase p θ) +
      -L.buffer.ι p.2 • L.U p θ := by
    rw [rest,Geometry.residual]
    module
  rw [h₄,h₃]

/-! ### Norms -/

variable (L) {r : ℕ}

/-- The spatial Hilbert norm of a tensor field in the frame of the buffer. -/
def hilbert (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (p : ℝ × Space) : ℝ≥0∞ :=
  ‖spatialLength L.frame p (T p)‖ₑ

/-- The norm `sup_v ‖T‖_{L^q(H_{v,ω},dt dA)}` on the own faces, for the times in `I`. -/
def own (I : Set ℝ) (θ : Sphere) (q : ℝ≥0∞) (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ v, eLpNorm (L.hilbert T) q ((face L.phase v θ).restrict (I ×ˢ univ))

/-- The norm of `L^q(dV)` with `dV = n dt dμ_t`, for the times in `I`. -/
def bulk (I : Set ℝ) (q : ℝ≥0∞) (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  eLpNorm (L.hilbert T) q ((slabVolume L.slab).restrict (I ×ˢ univ))

/-- The supremum of the spatial Hilbert norm over the times in `I`, all points and angles. -/
def supremum (I : Set ℝ) (T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ I, ⨆ x, ⨆ θ, L.hilbert (fun p => T p θ) (t,x)

end Localized
end Curvature.Optical.MassiveShear
