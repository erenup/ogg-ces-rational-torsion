"""Verify the executable sources and arithmetic inputs used by the replay commands."""

from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PINNED = {
    'data/survey.tsv': '4b6c7d5a84b7f6257ae2a5c0db9f83947af1e1b58e60b449b1d8be11402229d6',
    'CHECKS/SECOND-CF_TABLE.json': 'e16858e689a8bd1f17205557b53ee12a62086fb2fef22e831f43c5c05af4a204',
    'CHECKS/second_cf.py': '9da26a077ea7720877327f4ff01cbcddc53d789195d37bfe07ea0256c8f073f4',
    'CHECKS/second_ext.py': '88d6d24e0e1bff7034f2718a53f323c3ffd55bbdf29aae78e7c0bbd591c388d3',
    'CHECKS/second_jhf.py': 'f8e2f2b7bc6f3f1c37cb20f93f053ebe8793280401f9cd339fccfe7190ecb478',
    'CHECKS/branch_presentation.py': 'a21aad1dfca0d78b9dfc1e4888b702dcb88c10ba46a81ddd1ddf172c569d94f3',
    'CHECKS/formula.py': '9ab1d747b610b735575cfc09a30d4f274bee93bfeb0307d0d7af04d0b282ddb7',
    'CHECKS/hecke/comparison.py': 'a02577c5e41c803b1dd735186be25f4301ff18ce15f15d0bfdffdd0a1fc59828',
    'CHECKS/hecke/counts.tsv': '5213bb0a7afb3e5dded187e1c1e73bc96423eb6cce90884b062acc3a22e1968a',
    'CHECKS/hecke/curves.py': '9ce295a7ec995ec9b680dba18af953a0ed014723ecf6c48e79142a762628ffa0',
    'CHECKS/hecke/lib/certificate.py': 'ac5d339e015a7132388fed31ba2ef3d58101134ba123a69202ed8ae8a3e76e0a',
    'CHECKS/hecke/lib/cusp_lattice.py': '8bbea6c8438ffbf88210e0d1e8bda55ea0e19e8cd2b107c6780ffe7a93faa9c6',
    'CHECKS/hecke/lib/cusp_periods.py': 'd072fc4e5911fffe100c0413d9360e68852d9699f6b2eedd74914f601dce3cc5',
    'CHECKS/hecke/lib/farey.py': 'a53a0f663b60927b1e85b153c2eadeb8973650138c8537cb101f54704f7b95e3',
    'CHECKS/hecke/lib/geometry.py': '0b32be302f5b07c57fe159bbe705c058eb0183843e466e8b2682e9ecf6abc76d',
    'CHECKS/hecke/lib/linear.py': '97758c78b61e37425dbf55dfa258c9dc0e0705d98e5f8f1b9cd1d3a949d2adb0',
    'CHECKS/hecke/lib/operators.py': 'dc6282c2dc088cc0b474862412ede06a160b2f4adac3b7e42146a546394decd3',
    'CHECKS/hecke/lib/surface.py': '295276a9a101993ded37a367cfaf41b39a594ca34cdd6d95246aecc72b6eb0c5',
    'CHECKS/hecke/lib/torsion.py': 'f12e4bcc93294f58ab16403838f4759bca86677411a454ad50b9ffbbd4236d97',
    'CHECKS/hecke/periods.py': '651a5338d32a0fc695a09c4fd7152178e2b7b8b03057940a57ad85797d0e269b',
    'CHECKS/hecke/primary_controls.py': '919a0a3b010b34cbd7ae9a3f53ba82a3d159ce24b5c22779fa1afd91bcad9395',
    'CHECKS/hecke/roots.py': 'aaf217572f9089e01f18f4067531049e3bbd8ff4b880894df3a00a246977c225',
    'CHECKS/hecke/screen.py': '8d38ad70d298aeb95c9dc57aeb7388d3d5428167c93fe33a204c5232eb48e23a',
    'CHECKS/hecke/stable.tsv': 'e986e30a7de8fd0e85a130b28e47f26ac938a96b7cdcd81271096bd70fb6433b',
    'CHECKS/hecke/transfer.py': '1df779a5f21f1ba9a9036183230012b9dfd42577117daaa413d2ac2d0ef4245b',
    'CHECKS/hecke/transfer_controls.py': '452fc0e5fe46becc149704e99d8bdb5889c28b08669588e6b499544ef9c33c56',
    'CHECKS/hecke/twists.py': '3b4ae62c04132fb74dddfda2e0ad92cb25ab84a48f64a57607ab67b0faf63eb1',
    'CHECKS/hecke/twists_controls.py': '69265ba008f66e3ac7a895895c2c1a8656a904b37db34f5c85bd8dbb21cb2225',
    'CHECKS/hecke/winding_survey.py': '61c8e10951901fa8eea59a2af205fa66f5084191676ec4b5d51ff905100f47ca',
    'CHECKS/hecke/windings.py': '8e1cabfe216072a8625461b41436303a5bcc0d641c0e8ee21a7e3fa0fcd2457d',
    'CHECKS/independent/cert_weight_zero.py': '84ca35ba0d95d5e9017d4b6f0891360a97ac13a464bd16d339bb9aefb3dad4d5',
    'CHECKS/subgroups.py': 'ba4f09188288e9c90b95a1d443dac907620fe09bcabb0227f0bc8e823808cb79',
    'CHECKS/table.out': 'aa69d5eef9609521d513c7bf7ff00635c4ac543942dee8cd7bb94be017ea59a3',
    'CHECKS/table.py': '2585f4400f5a47101f5c5d3dd5380d6fdb4596ad69a3cea516498ac7248874e7',
    'CHECKS/unit_cocycle_85.py': '52ae8ada2fffc2e4fef1d1c73dbe55d5ccdc7eafa27141b726b894834ed2f94e',
}


def main():
    verified = []
    for name, expected in PINNED.items():
        try:
            actual = sha256((ROOT / name).read_bytes()).hexdigest()
        except OSError:
            print('CONTROLLED REFUSAL: missing or unreadable input')
            return 1
        if actual != expected:
            print('CONTROLLED REFUSAL: input digest mismatch')
            return 1
        verified.append((name, actual))
    for name, actual in verified:
        print('OK', name, actual)
    print(f'PASS pinned_inputs={len(PINNED)}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
