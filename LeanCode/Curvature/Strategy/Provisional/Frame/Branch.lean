import Curvature.Optical.InitialCap.Slab.GraphFrame
import Curvature.Optical.MassiveShear.Prefix.FaceOf
import Curvature.Strategy.Provisional.CapEvolution
import Curvature.Strategy.Provisional.Ordinary.PlanarFace

/-!
# The graph labels of a prefix as a branch of the sharp prefix

For Lemmas `st:fd152-2:frame` and `st:fd152-2:sharp`. For each sign and angle the graph chart of the
labels straightens all levels of `v_σ` at once. With the signed closed data `U = v_σ`, the given
orientation and the comparison of the prefix and of the labels it is a branch of
`st:fd112-2:prefix`.
On the level c the chart of the branch is the face of the labels, its vectors `Z_i` are the
coordinate vectors `∂_{y^i}X`, and the frame `γ(0)^{-1/2}∂_y` is positively oriented. The equation
of the parallel frame is linear, so the frame exists on the whole prefix without any bound.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology MatrixOrder
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Bootstrap (Root.frame Root.matrix Root.entries Root.matrix_eq Root.transition)
open Optical.NormalData (Event Sign)
open Parabolic (spatialDeriv)
open Sharp.Frame (basis Basis₂)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

/-- The prefix with the increasing phase `-v_σ` as the geometry of a family of faces. -/
def phaseGeometry (T : TransportedDatum S) (o : T.slab.Oriented) (σ : Sign) :
    MassiveShear.Geometry S where
  pos := T.pos
  slab := T.slab
  phase := T.phase σ
  le_one := T.le_one
  o := o
  vacuum := T.vacuum
  maximal := T.maximal

theorem capDatum_V (σ : Sign) (θ : Sphere) {p : Event} (hp : p.1 ∈ Icc 0 S) :
    ((capDatum T σ θ).V p).2 = T.V σ p θ :=
  congrArg Prod.snd (((T.phase σ).closed_V (mem_univ θ) T.pos rfl T.vacuum T.maximal p).trans
    (T.phase_N hp))

private theorem compare {D K a b : ℝ} (hD : 1 ≤ D) (h : D ≤ K) (ha : 0 ≤ a)
    (hb : D⁻¹ * a ≤ b ∧ b ≤ D * a) : K⁻¹ * a ≤ b ∧ b ≤ K * a :=
  ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hD) h) ha).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_right h ha)⟩

namespace FaceChart

variable {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ)

/-- The map `v ↦ Z_v` as a continuous linear map. -/
def pushL (p : ℝ × FaceLabels) : R₂ →L[ℝ] ℝ × Space :=
  (ContinuousLinearMap.inr ℝ ℝ Space).comp ((spatialDeriv C.X p).comp (.inr ℝ ℝ R₂))

theorem pushL_apply (p : ℝ × FaceLabels) (v : R₂) : C.pushL p v = C.push p v := rfl

theorem push_eq (p : ℝ × FaceLabels) (v : R₂) :
    C.push p v = v 0 • C.tangent p 0 + v 1 • C.tangent p 1 := by
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [← pushL_apply,map_add,map_smul,map_smul]
  rfl

/-- The multilinear form of a covariant field in the labels has the values `F(Z_{v₁},…,Z_{v_k})`. -/
theorem form_planeField (c : ℝ) {k : ℕ} (F : SlotField k) (z : ℝ × R₂) (v : Fin k → R₂) :
    PlaneEnergy.form (C.planeField c F z) v =
      F (C.face c z) fun i => C.push (z.1,(c,z.2)) (v i) := by
  refine DFunLike.congr_fun (Basis.ext_multilinear (fun _ : Fin k => basis)
    (f := (PlaneEnergy.form (C.planeField c F z)).toMultilinearMap)
    (g := ((F (C.face c z)).compContinuousLinearMap
      fun _ => C.pushL (z.1,(c,z.2))).toMultilinearMap) fun w => ?_) v
  refine (PlaneEnergy.form_basis _ Fin.elim0 w).trans ((C.planeField_components c F z _ w).trans ?_)
  refine congrArg (F (C.face c z)) (funext fun i => ?_)
  change C.push (z.1,(c,z.2)) (EuclideanSpace.basisFun (Fin 2) ℝ (w i)) =
    C.push (z.1,(c,z.2)) (basis (w i))
  rw [basis,OrthonormalBasis.coe_toBasis]

end FaceChart

/-- Covariant tensors on the plane which agree on all words of one basis are equal. -/
theorem form_ext {k : ℕ} {U V : Tensor R₂ 0 k} (e : Basis₂)
    (h : ∀ w : Fin k → Fin 2, PlaneEnergy.form U (e ∘ w) = PlaneEnergy.form V (e ∘ w)) : U = V :=
  (Tensor.covariantEquiv R₂ k).injective (Basis.ext_multilinear (fun _ : Fin k => e) h)

theorem frameVolume_congr {F F' : (ℝ × Space) ≃ₗ[ℝ] Dual ℝ (ℝ × Space)}
    {w : Orientation ℝ (ℝ × Space) (Fin 4)}
    {a a' b b' x x' y y' : ℝ × Space} (hF : F = F')
    (ha : a = a') (hb : b = b') (hx : x = x') (hy : y = y') :
    Bel.volume F w ![a,b,x,y] = Bel.volume F' w ![a',b',x',y'] := by
  subst hF ha hb hx hy
  rfl

namespace PrefixLabels

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere)

/-- The graph chart at one sign and angle as a branch, for the larger one of the comparison
constants of the labels and of the prefix. -/
def branch : Bootstrap.Branch (max D Λ) S σ θ where
  time := ⟨T.pos,T.le_one⟩
  one := H.one.trans (le_max_left _ _)
  d := capDatum T σ θ
  full _ _ := mem_univ _
  o := (T.phase σ).closedOrientation (mem_univ θ) T.pos rfl T.vacuum T.maximal o
  x := (L.graphChart σ θ).X
  smooth := (L.graphChart σ θ).smooth
  diffeo t _ := ⟨L.graph σ θ t,rfl⟩
  phase t ht y := (neg_neg _).trans ((L.graphChart σ θ).level t ht y)
  velocity t ht y := by
    refine ((L.graphChart σ θ).velocity y t ht).congr_deriv ?_
    exact congrArg (T.slab.n (t,(L.graphChart σ θ).X (t,y)) • ·)
      (capDatum_V σ θ (p := (t,(L.graphChart σ θ).X (t,y))) ht).symm
  axes := ⟨fun i => (L.plane σ θ i : Space),adaptedAxes_normal _,adaptedAxes_plane _⟩
  graph z y i := (real_inner_comm _ _).trans
    (congrArg (fun q : FaceLabels => q.2 i) (L.graph_zero σ θ (z,y)))
  metric t ht u v := compare h.one (le_max_right _ _) (sq_nonneg _) (h.comparison t ht u v)
  straight t ht y w := compare H.one (le_max_left _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (H.graph σ θ t ht y w)
  lapse p hp := h.lapse p.1 hp.1 p.2

section Level

variable (c : ℝ)

theorem branch_point (z : ℝ × R₂) :
    ((L.branch H σ θ).geometry c).Φ z = (L.graphChart σ θ).face c z := rfl

/-- The vectors `Z_v` of the branch are the coordinate vectors of the labels. -/
theorem branch_vector {z : ℝ × R₂} (hz : z ∈ ClosedData.cylinder 0 S R₂) (v : R₂) :
    ((0:ℝ),((L.branch H σ θ).geometry c).Z z v) = (L.graphChart σ θ).push (z.1,(c,z.2)) v :=
  congrArg (Prod.mk (0:ℝ)) ((L.branch H σ θ).face_deriv c hz.1 z.2 v)

theorem branch_metric {z : ℝ × R₂} (hz : z ∈ ClosedData.cylinder 0 S R₂) (v w : R₂) :
    ((L.branch H σ θ).geometry c).γ z v w =
      (L.graphChart σ θ).metric (z.1,(c,z.2)) (0,v) (0,w) := by
  have h₁ := (L.branch H σ θ).face_deriv c hz.1 z.2
  rw [FaceChart.metric_apply]
  exact congr (congrArg (fun u : Space → ℝ => u) (congrArg (fun u : Space =>
    (T.slab.slice (z.1,(L.graphChart σ θ).X (z.1,(c,z.2))) u : Space → ℝ)) (h₁ v))) (h₁ w)

/-- The section matrix of the labels is the Gram matrix of the branch at all times. -/
theorem branch_gram {z : ℝ × R₂} (hz : z ∈ ClosedData.cylinder 0 S R₂) :
    ((L.branch H σ θ).geometry c).gram z = (L.graphChart σ θ).sectionMatrix (z.1,(c,z.2)) := by
  refine Matrix.ext fun i j => ?_
  rw [Hodge.Geometry.gram_apply]
  refine (L.branch_metric H σ θ c hz _ _).trans ?_
  simp [FaceChart.sectionMatrix,Buffer.gram,basis]

/-- The cap metric of the branch is the section matrix of the labels. -/
theorem branch_plane (y : R₂) : ((L.branch H σ θ).P₀ c).matrix y =
    (L.graphChart σ θ).sectionMatrix (0,(c,y)) := by
  refine Matrix.ext fun i j => ?_
  refine (L.branch_metric H σ θ c (z := (0,y)) ⟨zero_time T,mem_univ _⟩ _ _).trans ?_
  simp [FaceChart.sectionMatrix,Buffer.gram,Sobolev.axis]

/-- The prescribed cap frame has the components `γ(0)^{-1/2}` of the labels. -/
theorem branch_frame (y : R₂) (i j : Fin 2) : Root.frame ((L.branch H σ θ).P₀ c) y i j =
    (L.graphChart σ θ).rootMatrix (0,(c,y)) j i := by
  rw [Root.entries,Root.matrix_eq,L.branch_plane]
  rfl

theorem branch_push (y : R₂) (i : Fin 2) : (L.graphChart σ θ).push (0,(c,y))
    (Root.frame ((L.branch H σ θ).P₀ c) y i) = (L.graphChart σ θ).rootFrame (0,(c,y)) i := by
  rw [FaceChart.push_eq,L.branch_frame,L.branch_frame]
  rfl

/-- The prescribed cap frame is positively oriented with `(T,N)`. -/
theorem branch_oriented : (L.branch H σ θ).Oriented c := by
  intro y
  have hz : ((0:ℝ),y) ∈ ClosedData.cylinder 0 S R₂ := ⟨zero_time T,mem_univ _⟩
  have hR := MassiveShear.Prefix.realizes_closed (phaseGeometry T o σ) θ
  have hp : ((0:ℝ),(L.graphChart σ θ).X (0,(c,y))).1 ∈ Icc 0 S := zero_time T
  have hv := (L.positive σ θ).volume (c,y)
  have hd := ((L.branch H σ θ).chart c).mem (((L.branch H σ θ).chart c).initial y)
  have hF := hR.flat_eq hp hd
  have hT := hR.T_eq hp
  have hV := hR.V_eq hp
  have h₀ := (L.branch_vector H σ θ c hz (Root.frame ((L.branch H σ θ).P₀ c) y 0)).trans
    (L.branch_push H σ θ c y 0)
  have h₁ := (L.branch_vector H σ θ c hz (Root.frame ((L.branch H σ θ).P₀ c) y 1)).trans
    (L.branch_push H σ θ c y 1)
  exact (frameVolume_congr hF hT hV h₀ h₁).trans hv

/-- The positive parallel frame with the cap value `γ(0)^{-1/2}∂_y` exists on the whole prefix. -/
theorem exists_frame : ∃ e : ℝ → R₂ → Basis₂, Hodge.Parallel ((L.branch H σ θ).geometry c) e ∧
    (∀ t ∈ Icc 0 S, ∀ y, 0 < (Tensor.transition (e t y) basis).det) ∧
    (∀ z, ∀ hz : z ∈ ClosedData.cylinder 0 S R₂, let G := (L.branch H σ θ).geometry c
      G.d.volume G.o (G.Φ z) (G.mem hz) ![G.d.T (G.Φ z),G.d.V (G.Φ z),
        (0,G.Z z (e z.1 z.2 0)),(0,G.Z z (e z.1 z.2 1))] = 1) ∧
    ∀ y, e 0 y = Root.frame ((L.branch H σ θ).P₀ c) y := by
  obtain ⟨⟨g,e,hp,hq,hr⟩,hg,h₀,-⟩ :=
    (L.branch H σ θ).exists_setting c (L.branch_oriented H σ θ c)
  cases hg
  exact ⟨e,hp,hq,hr,h₀⟩

/-- The graph face of level c with its positive parallel frame. -/
def setting : Hodge.Setting S Space Space where
  toGeometry := (L.branch H σ θ).geometry c
  e := (L.exists_frame H σ θ c).choose
  parallel := (L.exists_frame H σ θ c).choose_spec.1
  positive := (L.exists_frame H σ θ c).choose_spec.2.1
  oriented := (L.exists_frame H σ θ c).choose_spec.2.2.1

theorem setting_initial (y : R₂) :
    (L.setting H σ θ c).e 0 y = Root.frame ((L.branch H σ θ).P₀ c) y :=
  (L.exists_frame H σ θ c).choose_spec.2.2.2 y

/-- The setting lies over the level `-v_σ = -c` of the increasing phase. -/
theorem carries :
    MassiveShear.Prefix.Carries (L.setting H σ θ c) (phaseGeometry T o σ) (-c) θ where
  data := MassiveShear.Prefix.realizes_closed (phaseGeometry T o σ) θ
  label := (neg_neg c).symm
  orientation _ _ := rfl
  initial y := by
    rw [L.setting_initial]
    exact (Root.transition _ y).trans (Root.matrix_eq _ y)

/-- The graph face with its parallel frame as a face of the geometry of the increasing phase. -/
def graphFace : MassiveShear.Face (phaseGeometry T o σ) (-c) θ := (L.carries H σ θ c).face

theorem graphFace_point (z : ℝ × R₂) :
    (L.graphFace H σ θ c).Φ z = (L.graphChart σ θ).face c z := rfl

theorem graphFace_vector {z : ℝ × R₂} (hz : z ∈ ClosedData.cylinder 0 S R₂) (i : Fin 2) :
    (L.graphFace H σ θ c).E z i =
      (L.graphChart σ θ).push (z.1,(c,z.2)) ((L.setting H σ θ c).e z.1 z.2 i) :=
  L.branch_vector H σ θ c hz _

end Level

end PrefixLabels
end Curvature.Strategy.Provisional
