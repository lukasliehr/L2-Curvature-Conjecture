import Curvature.Measure.Coarea.Transported.Basic

/-!
# Restricting transported spacetime coordinates to one label

In st:coarea:transported, the forward and inverse maps both preserve
the fixed label. The domain can be empty, and a point on the level
is needed only to supply a total representative of the inverse chart.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)
variable [IsManifold I ∞ M]

local notation "R" => (𝓡∂ 3)
local notation "B" => 𝓘(ℝ,ℝ × Plane)
local notation "F" => 𝓘(ℝ,ℝ × (ℝ × Plane))

namespace TransportedFoliation

variable {h} {J' : Set ℝ} {W : Set (ℝ × Plane)} (Φ : TransportedFoliation h J' W)

def sliceDomain (W : Set (ℝ × Plane)) (s : ℝ) : Set Plane := (fun w => (s,w)) ⁻¹' W

def insert (s : ℝ) (z : ℝ × Plane) : ℝ × (ℝ × Plane) := (z.1,(s,z.2))
def project (z : ℝ × (ℝ × Plane)) : ℝ × Plane := (z.1,z.2.2)

theorem insert_smooth (s : ℝ) : ContDiff ℝ ∞ (insert s) := by
  unfold insert
  fun_prop

theorem project_smooth : ContDiff ℝ ∞ project := by
  unfold project
  fun_prop

omit [IsManifold I ∞ M] in
theorem source_open : IsOpen Φ.source := Φ.source_eq.symm ▸ Φ.open_time.prod Φ.open_space

omit [IsManifold I ∞ M] in
theorem insert_maps (s : ℝ) : MapsTo (insert s) (J' ×ˢ sliceDomain W s) Φ.source := by
  rw [Φ.source_eq]
  exact fun _ hx => hx

omit [IsManifold I ∞ M] in
theorem insert_level (s : ℝ) {z : ℝ × Plane} (hz : z ∈ J' ×ˢ sliceDomain W s) :
    Φ.toFun (insert s z) ∈ range (Subtype.val : Sheet u s → M) :=
  ⟨⟨_,Φ.label _ (Φ.insert_maps s hz)⟩,rfl⟩

omit [IsManifold I ∞ M] in
theorem inverse_level {s : ℝ} {p : Sheet u s} (hp : p.val ∈ Φ.target) :
    (Φ.invFun p.val).2.1 = s := by
  rw [← Φ.label _ (Φ.map_target' hp), Φ.right_inv' hp]
  exact p.property

omit [IsManifold I ∞ M] in
theorem insert_project {s : ℝ} {p : Sheet u s} (hp : p.val ∈ Φ.target) :
    insert s (project (Φ.invFun p.val)) = Φ.invFun p.val := by
  exact Prod.ext rfl (Prod.ext (Φ.inverse_level hp).symm rfl)

variable (s : ℝ) [Nonempty (Sheet u s)]

def restrictMap : PartialEquiv (ℝ × Plane) (Sheet u s) where
  source := J' ×ˢ sliceDomain W s
  target := Subtype.val ⁻¹' Φ.target
  toFun z := Function.invFun Subtype.val (Φ.toFun (insert s z))
  invFun x := project (Φ.invFun x.val)
  map_source' y hy := by
    rw [mem_preimage, Function.invFun_eq (Φ.insert_level s hy)]
    exact Φ.map_source' (Φ.insert_maps s hy)
  map_target' x hx := by
    change insert s (project (Φ.invFun x.val)) ∈ J' ×ˢ W
    rw [Φ.insert_project hx,← Φ.source_eq]
    exact Φ.map_target' hx
  left_inv' y hy := by
    rw [Function.invFun_eq (Φ.insert_level s hy), Φ.left_inv' (Φ.insert_maps s hy)]
    rfl
  right_inv' x hx := by
    rw [Φ.insert_project hx, Φ.right_inv' hx, Function.leftInverse_invFun Subtype.val_injective x]

omit [IsManifold I ∞ M] in
theorem restrict_apply {z : ℝ × Plane} (hz : z ∈ J' ×ˢ sliceDomain W s) :
    ((Φ.restrictMap s).toFun z).val = Φ.toFun (insert s z) :=
  Function.invFun_eq (Φ.insert_level s hz)

theorem restrict_smooth : letI := (h.atlas s).charted
    ContMDiffOn B R ∞ (Φ.restrictMap s).toFun (J' ×ˢ sliceDomain W s) := by
  letI := (h.atlas s).charted
  apply (h.atlas s).corestrict
  exact (Φ.smooth.comp (insert_smooth s).contMDiff.contMDiffOn
    (Φ.insert_maps s)).congr (fun _ hz => Φ.restrict_apply s hz)

theorem inverse_smooth : letI := (h.atlas s).charted
    ContMDiffOn R B ∞ (Φ.restrictMap s).invFun (Subtype.val ⁻¹' Φ.target) := by
  letI := (h.atlas s).charted
  exact project_smooth.contMDiff.comp_contMDiffOn
    (Φ.smooth_inv.comp (h.atlas s).inclusion.contMDiffOn fun _ hz => hz)

omit [IsManifold I ∞ M] in
theorem restrict_deriv {z : ℝ × Plane} (hz : z ∈ J' ×ˢ sliceDomain W s) (v : ℝ × Plane) :
    mfderiv B I (Subtype.val ∘ (Φ.restrictMap s).toFun) z v =
      mfderiv F I Φ.toFun (insert s z) (v.1,(0,v.2)) := by
  let L := (ContinuousLinearMap.fst ℝ ℝ Plane).prod
    ((0 : (ℝ × Plane) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Plane))
  have hd : HasFDerivAt (insert s) L z :=
    (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.prodMk
      ((hasFDerivAt_const s z).prodMk (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt)
  have ho : IsOpen (sliceDomain W s) :=
    Φ.open_space.preimage (continuous_const.prodMk continuous_id)
  have he : Subtype.val ∘ (Φ.restrictMap s).toFun =ᶠ[𝓝 z] Φ.toFun ∘ insert s :=
    ((Φ.open_time.prod ho).eventually_mem hz).mono fun _ hy => Φ.restrict_apply s hy
  have H := he.mfderiv_eq (I := B) (I' := I)
  have hΦ := (Φ.smooth.contMDiffAt
    (Φ.source_open.mem_nhds (Φ.insert_maps s hz))).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hΦ hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv] at H
  exact DFunLike.congr_fun H v

def restrict : TransportedChart h s J' (sliceDomain W s) where
  toPartialEquiv := Φ.restrictMap s
  optical := Φ.optical
  interval := Φ.interval
  open_time := Φ.open_time
  subset := Φ.subset
  open_space := Φ.open_space.preimage (continuous_const.prodMk continuous_id)
  source_eq := rfl
  target_open := Φ.target_open.preimage continuous_subtype_val
  interior _ hp := Φ.interior _ hp
  smooth := Φ.restrict_smooth s
  smooth_inv := Φ.inverse_smooth s
  time z hz := by
    rw [Φ.restrict_apply s hz, Φ.time _ (Φ.insert_maps s hz)]
    rfl
  velocity z hz := by
    rw [Φ.restrict_deriv s hz, Φ.restrict_apply s hz]
    exact Φ.velocity _ (Φ.insert_maps s hz)

end TransportedFoliation
end Curvature.Coarea
